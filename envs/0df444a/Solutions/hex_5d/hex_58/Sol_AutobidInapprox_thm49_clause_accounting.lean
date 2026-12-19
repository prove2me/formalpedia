-- Prove2me | solution 1 for AutobidInapprox.thm49_clause_accounting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:12:39.178072+00:00
-- url     : https://prove2.me/submissions/8730e98d-0f60-4919-a2a8-cbfe5e4a41e5

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_12.hex_27.Thm_AutobidInapprox_wcsp_restrict_seq
import Theorems.hex_bb.hex_be.Thm_AutobidInapprox_clause_item_round

noncomputable section
open Classical
open AutobidInapprox

namespace WCA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

lemma vCC (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 + ε := by
  simp [wcspInstance]
lemma vCI (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 1)) = (1 + ε) / M := by
  simp [wcspInstance]
lemma vC_other (c c' : ι) (h : c ≠ c') (k : Fin 2) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c', k)) = 0 := by
  simp [wcspInstance, h]
lemma vown_pos (hε : 0 < ε) (c : ι) (k : Fin 2) :
    0 < (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, k)) (Sum.inr (c, k)) := by
  fin_cases k
  · simp [wcspInstance]; linarith
  · simp [wcspInstance]

lemma sum_Icc_affine (t : ℕ) (a b : ℝ) (f : ℕ → ℝ) :
    ∑ τ ∈ Finset.Icc 1 t, (a + b * f τ) = a * t + b * ∑ τ ∈ Finset.Icc 1 t, f τ := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum]
  simp [mul_comm]

end WCA

open WCA in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hseq : (wcspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) (c : ι) (t : ℕ)
    (ht : t ≤ T) :
    (wcspInstance d L ι cl η M K ε).cumValue x (Sum.inr (c, 0)) t =
        (1 + ε) * t + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t, x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) ∧
      (wcspInstance d L ι cl η M K ε).cumPayment m x (Sum.inr (c, 0)) t ≤
        ∑ τ ∈ Finset.Icc 1 t,
            (wcspInstance d L ι cl η M K ε).highestOther (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 0)) +
          (1 + ε) * ∑ τ ∈ Finset.Icc 1 t, x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hz1, hz2, _⟩ := wcsp_restrict_seq d L ι cl η M K ε β hη hK hM hε T m x hseq
  obtain ⟨hT, hauc, _⟩ := hseq
  set W := wcspInstance d L ι cl η M K ε with hW
  have hIM : W.M = M := rfl
  -- per-round facts about the clause autobidder `C = (c, 0)`
  have hround : ∀ τ ∈ Finset.Icc 1 T,
      (∑ j, x τ (Sum.inr (c, 0)) j * W.val (Sum.inr (c, 0)) j =
        (1 + ε) + (1 + ε) / M * x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) ∧
      (∑ j, x τ (Sum.inr (c, 0)) j * W.highestOther (m τ) (Sum.inr (c, 0)) j ≤
        W.highestOther (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 0)) +
          (1 + ε) * x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) := by
    intro τ hτ
    obtain ⟨hm, hx, htop, hcol⟩ := hauc τ hτ
    -- `C` gets nothing of the other clause blocks
    have hoth : ∀ c' k, c' ≠ c → x τ (Sum.inr (c, 0)) (Sum.inr (c', k)) = 0 := by
      intro c' k hc'
      by_contra hne
      have hpos := lt_of_le_of_ne (hx (Sum.inr (c, 0)) _).1 (Ne.symm hne)
      have h1 := htop _ _ hpos (Sum.inr (c', k))
      simp only [Instance.bid] at h1
      rw [vC_other d L ι cl η M K ε c c' (Ne.symm hc') k, mul_zero] at h1
      have hv := vown_pos d L ι cl η M K ε hε c' k
      have hm1 := (hm (Sum.inr (c', k))).1
      nlinarith
    -- `C` gets all of its clause item
    set A : Finset ((Fin d × L) ⊕ (ι × Fin 2)) := (cl c).map ⟨Sum.inl, Sum.inl_injective⟩
      with hA
    have hcir := clause_item_round W (Sum.inr (c, 0)) (Sum.inr (c, 0)) A ε hε hM
      (vCC d L ι cl η M K ε c) (by simp [hA])
      (by
        intro a ha
        rw [hA, Finset.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        simp [hW, wcspInstance, hp])
      (by
        rintro (p | ⟨c', a⟩) hne hnA
        · have hp : p ∉ cl c := fun hp => hnA (by rw [hA, Finset.mem_map]; exact ⟨p, hp, rfl⟩)
          simp [hW, wcspInstance, hp]
        · by_cases hc : c' = c
          · subst hc
            fin_cases a
            · exact absurd rfl hne
            · simp [hW, wcspInstance]
          · simp [hW, wcspInstance, hc])
      (m τ) hm (fun i => x τ i (Sum.inr (c, 0))) (fun i => (hx i _).1) (fun i h => htop i _ h)
      (hcol _)
    have hcl : x τ (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 := hcir.1
    -- only the two items of the clause block carry allocation
    have hzero : ∀ j, j ≠ Sum.inr (c, 0) ∧ j ≠ Sum.inr (c, 1) → x τ (Sum.inr (c, 0)) j = 0 := by
      rintro (q | ⟨c', k⟩) ⟨h0, h1⟩
      · exact hz1 τ hτ _ q
      · by_cases hc : c' = c
        · subst hc
          fin_cases k
          · exact absurd rfl h0
          · exact absurd rfl h1
        · exact hoth c' k hc
    have hne01 : (Sum.inr (c, 0) : (Fin d × Option L) ⊕ (ι × Fin 2)) ≠ Sum.inr (c, 1) := by simp
    constructor
    · rw [Fintype.sum_eq_add _ _ hne01 (fun j hj => by rw [hzero j hj, zero_mul]), hcl,
        vCC, vCI]
      ring
    · rw [Fintype.sum_eq_add _ _ hne01 (fun j hj => by rw [hzero j hj, zero_mul]), hcl, one_mul]
      have hxC := (hx (Sum.inr (c, 0)) (Sum.inr (c, 1)))
      rcases eq_or_lt_of_le hxC.1 with h0 | hpos
      · rw [← h0]; simp
      · -- the price of the incumbent clause item is at most `C`'s own bid `≤ 1 + ε`
        have hbid : W.bid (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 1)) ≤ 1 + ε := by
          simp only [Instance.bid]
          rw [vCI]
          have hmC := (hm (Sum.inr (c, 0))).2
          rw [hIM] at hmC
          calc m τ (Sum.inr (c, 0)) * ((1 + ε) / M) ≤ M * ((1 + ε) / M) :=
                mul_le_mul_of_nonneg_right hmC (by positivity)
            _ = 1 + ε := by field_simp
        have hho : W.highestOther (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 1)) ≤ 1 + ε :=
          ho_le W (m τ) _ _ (by linarith) (fun i' _ => le_trans (htop _ _ hpos i') hbid)
        have := mul_le_mul_of_nonneg_left hho hxC.1
        linarith
  have hsub : ∀ τ ∈ Finset.Icc 1 t, τ ∈ Finset.Icc 1 T := by
    intro τ hτ; simp only [Finset.mem_Icc] at hτ ⊢; omega
  constructor
  · unfold Instance.cumValue
    rw [Finset.sum_congr rfl (fun τ hτ => (hround τ (hsub τ hτ)).1), sum_Icc_affine]
  · unfold Instance.cumPayment
    calc ∑ τ ∈ Finset.Icc 1 t, ∑ j, x τ (Sum.inr (c, 0)) j * W.highestOther (m τ) (Sum.inr (c, 0)) j
        ≤ ∑ τ ∈ Finset.Icc 1 t, (W.highestOther (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 0)) +
            (1 + ε) * x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) :=
          Finset.sum_le_sum (fun τ hτ => (hround τ (hsub τ hτ)).2)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
