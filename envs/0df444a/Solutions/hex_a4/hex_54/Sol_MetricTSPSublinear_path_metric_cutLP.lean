-- Prove2me | solution 1 for MetricTSPSublinear.path_metric_cutLP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:43:05.98558+00:00
-- url     : https://prove2.me/submissions/aea91ffc-109f-4444-a821-d1a47501587a

import Mathlib
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    cutLP (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) Finset.univ = (n : ℝ) - 1 := by
  classical
  set d : Fin n → Fin n → ℝ := fun i j => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| with hd
  have hcost : ∀ i j : Fin n, DoublingMST.edgeCost d s(i, j) = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    intro i j
    simp only [DoublingMST.edgeCost, Sym2.lift_mk, hd, abs_sub_comm ((j : ℕ) : ℝ), min_self]
  have hmemcut : ∀ (S B : Finset (Fin n)) (i j : Fin n), s(i, j) ∈ cutEdges S B ↔
      (i ∈ B ∧ j ∈ S \ B) ∨ (j ∈ B ∧ i ∈ S \ B) := by
    intro S B i j
    simp only [cutEdges, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact Or.inl ⟨ha, hb⟩
      · subst h1; subst h2; exact Or.inr ⟨ha, hb⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨(i, j), ⟨ha, hb⟩, rfl⟩
      · exact ⟨(j, i), ⟨ha, hb⟩, Sym2.eq_swap⟩
  have hcutsub : ∀ B : Finset (Fin n), cutEdges Finset.univ B ⊆ pairsIn Finset.univ := by
    intro B e he
    induction e using Sym2.ind with
    | h i j =>
      rw [hmemcut] at he
      simp only [pairsIn, Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true,
        true_and, Sym2.mk_isDiag_iff]
      rintro rfl
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (Finset.mem_sdiff.1 h2).2 h1
  -- prefix cuts
  set A : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun i => (i : ℕ) ≤ k) with hA
  have hcount : ∀ e ∈ pairsIn (Finset.univ : Finset (Fin n)),
      DoublingMST.edgeCost d e =
        ∑ k ∈ Finset.range (n - 1), if e ∈ cutEdges Finset.univ (A k) then (1 : ℝ) else 0 := by
    intro e _
    induction e using Sym2.ind with
    | h i j =>
      rw [hcost, Finset.sum_boole]
      have hfil : (Finset.range (n - 1)).filter (fun k => s(i, j) ∈ cutEdges Finset.univ (A k)) =
          (Finset.range (n - 1)).filter
            (fun k => ((i : ℕ) ≤ k ∧ ¬ (j : ℕ) ≤ k) ∨ ((j : ℕ) ≤ k ∧ ¬ (i : ℕ) ≤ k)) := by
        apply Finset.filter_congr
        intro k _
        rw [hmemcut]; simp [hA]
      rw [hfil]
      have hi := i.isLt
      have hj := j.isLt
      rcases le_total (i : ℕ) (j : ℕ) with hij | hij
      · have : (Finset.range (n - 1)).filter
            (fun k => ((i : ℕ) ≤ k ∧ ¬ (j : ℕ) ≤ k) ∨ ((j : ℕ) ≤ k ∧ ¬ (i : ℕ) ≤ k)) =
            Finset.Ico (i : ℕ) j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [this, Nat.card_Ico, Nat.cast_sub hij, abs_sub_comm, abs_of_nonneg (by
          simp only [sub_nonneg]; exact_mod_cast hij)]
      · have : (Finset.range (n - 1)).filter
            (fun k => ((i : ℕ) ≤ k ∧ ¬ (j : ℕ) ≤ k) ∨ ((j : ℕ) ≤ k ∧ ¬ (i : ℕ) ≤ k)) =
            Finset.Ico (j : ℕ) i := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [this, Nat.card_Ico, Nat.cast_sub hij, abs_of_nonneg (by
          simp only [sub_nonneg]; exact_mod_cast hij)]
  -- lower bound for every feasible point
  have hlow : ∀ x : Sym2 (Fin n) → ℝ, IsCutFeasible Finset.univ x →
      (n : ℝ) - 1 ≤ ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x e := by
    intro x ⟨hx0, hxc⟩
    calc (n : ℝ) - 1 = ∑ _k ∈ Finset.range (n - 1), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
      _ ≤ ∑ k ∈ Finset.range (n - 1), ∑ e ∈ cutEdges Finset.univ (A k), x e := by
          refine Finset.sum_le_sum fun k hk => hxc _ (Finset.subset_univ _) ?_ ?_
          · exact ⟨⟨0, by omega⟩, by simp [hA]⟩
          · intro h
            have hm : (⟨n - 1, by omega⟩ : Fin n) ∈ A k := by rw [h]; exact Finset.mem_univ _
            simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [Finset.mem_range] at hk; omega
      _ = ∑ k ∈ Finset.range (n - 1), ∑ e ∈ pairsIn Finset.univ,
            (if e ∈ cutEdges Finset.univ (A k) then (1 : ℝ) else 0) * x e := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter]
          congr 1
          ext e; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hcutsub _ h, h⟩, fun h => h.2⟩
      _ = ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hcount e he, Finset.sum_mul]
  -- the path edges
  have hn1 : ∀ i : Fin (n - 1), (i : ℕ) + 1 < n := fun i => by have := i.isLt; omega
  set f : Fin (n - 1) → Sym2 (Fin n) :=
    fun i => s(⟨i, by have := i.isLt; omega⟩, ⟨(i : ℕ) + 1, hn1 i⟩) with hf
  have hfinj : Function.Injective f := by
    intro a b h
    simp only [hf] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have e1 := congrArg Fin.val h1
      have e2 := congrArg Fin.val h2
      simp only at e1 e2
      omega
  set Pth := Finset.univ.image f with hPth
  set x0 : Sym2 (Fin n) → ℝ := fun e => if e ∈ Pth then 1 else 0 with hx0
  have hPsub : Pth ⊆ pairsIn Finset.univ := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    simp only [pairsIn, Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true,
      true_and, Sym2.mk_isDiag_iff, hf]
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  have hobj : ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x0 e = (n : ℝ) - 1 := by
    simp only [hx0, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have : (pairsIn Finset.univ).filter (fun e => e ∈ Pth) = Pth := by
      ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
    rw [this, hPth, Finset.sum_image (fun a _ b _ h => hfinj h)]
    have hc1 : ∀ i : Fin (n - 1), DoublingMST.edgeCost d (f i) = 1 := by
      intro i
      simp only [hf, hcost]
      push_cast
      rw [show ((i : ℕ) : ℝ) - ((i : ℕ) + 1) = -1 by ring]
      norm_num
    simp only [hc1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hx0nn : ∀ e, 0 ≤ x0 e := fun e => by simp only [hx0]; split_ifs <;> norm_num
  have hfeas : IsCutFeasible Finset.univ x0 := by
    refine ⟨hx0nn, ?_⟩
    intro B _ hBne hBne'
    have hex : ∃ i : Fin (n - 1), f i ∈ cutEdges Finset.univ B := by
      by_contra hno
      push Not at hno
      have hstep : ∀ m (hm : m + 1 < n),
          ((⟨m, by omega⟩ : Fin n) ∈ B ↔ (⟨m + 1, hm⟩ : Fin n) ∈ B) := by
        intro m hm
        have h := hno ⟨m, by omega⟩
        simp only [hf] at h
        rw [hmemcut] at h
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
        tauto
      have hall : ∀ m (hm : m < n), ((⟨m, hm⟩ : Fin n) ∈ B ↔ (⟨0, by omega⟩ : Fin n) ∈ B) := by
        intro m
        induction m with
        | zero => intro hm; exact Iff.rfl
        | succ m ih => intro hm; rw [← hstep m hm]; exact ih (by omega)
      by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ B
      · apply hBne'
        ext v
        simp only [Finset.mem_univ, iff_true]
        exact (hall v v.isLt).2 h0
      · obtain ⟨v, hv⟩ := hBne
        exact h0 ((hall v v.isLt).1 hv)
    obtain ⟨i, hi⟩ := hex
    calc (1 : ℝ) = x0 (f i) := by simp [hx0, hPth]
      _ ≤ ∑ e ∈ cutEdges Finset.univ B, x0 e :=
        Finset.single_le_sum (fun e _ => hx0nn e) hi
  unfold cutLP
  apply le_antisymm
  · apply csInf_le
    · exact ⟨(n : ℝ) - 1, by rintro t ⟨x, hx, rfl⟩; exact hlow x hx⟩
    · exact ⟨x0, hfeas, hobj.symm⟩
  · apply le_csInf
    · exact ⟨_, x0, hfeas, rfl⟩
    · rintro t ⟨x, hx, rfl⟩; exact hlow x hx
