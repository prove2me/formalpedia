-- Prove2me | solution 1 for AutobidInapprox.thm49_clause_msafe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:03:27.329345+00:00
-- url     : https://prove2.me/submissions/5bb0f290-3f9a-493f-b847-018ea97c1008

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

namespace WCM

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

abbrev W := wcspInstance d L ι cl η M K ε

lemma IM : (W d L ι cl η M K ε).M = M := rfl

lemma vCC (c : ι) : (W d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 + ε := by
  simp [wcspInstance]
lemma vCI (c : ι) : (W d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 1)) = (1 + ε) / M := by
  simp [wcspInstance]
lemma vII (c : ι) : (W d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
  simp [wcspInstance]
lemma vIC (c : ι) : (W d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 0)) = 0 := by
  simp [wcspInstance]
lemma vC_gadget (c : ι) (q : Fin d × Option L) :
    (W d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inl q) = 0 := rfl
lemma vC_other (c c' : ι) (h : c ≠ c') (k : Fin 2) :
    (W d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c', k)) = 0 := by
  simp [wcspInstance, h]
lemma vL_clause (p : Fin d × L) (c : ι) :
    (W d L ι cl η M K ε).val (Sum.inl p) (Sum.inr (c, 0)) = if p ∈ cl c then 1 / M else 0 := by
  simp [wcspInstance]
lemma vL_inc (p : Fin d × L) (c : ι) :
    (W d L ι cl η M K ε).val (Sum.inl p) (Sum.inr (c, 1)) = 0 := by
  simp [wcspInstance]
lemma vO (c c' : ι) (h : c' ≠ c) (a k : Fin 2) :
    (W d L ι cl η M K ε).val (Sum.inr (c', a)) (Sum.inr (c, k)) = 0 := by
  simp [wcspInstance, h]
lemma vOwn0 (c : ι) : (W d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 0)) = 1 + ε :=
  vCC d L ι cl η M K ε c

/-- Every item other than `C`'s two items is valued positively by someone other than `C`. -/
lemma witness [Nonempty L] (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hM : 1 ≤ M) (c : ι)
    (j : (Fin d × Option L) ⊕ (ι × Fin 2)) (hj0 : j ≠ Sum.inr (c, 0))
    (hj1 : j ≠ Sum.inr (c, 1)) :
    ∃ i', i' ≠ (Sum.inr (c, 0) : (Fin d × L) ⊕ (ι × Fin 2)) ∧
      0 < (W d L ι cl η M K ε).val i' j := by
  rcases j with ⟨i, o⟩ | ⟨c', k⟩
  · cases o with
    | none =>
      obtain ⟨σ⟩ := ‹Nonempty L›
      exact ⟨Sum.inl (i, σ), Sum.inl_ne_inr, by
        simp [wcspInstance, labelGadgets, labelGadget]; positivity⟩
    | some σ =>
      exact ⟨Sum.inl (i, σ), Sum.inl_ne_inr, by
        simp [wcspInstance, labelGadgets, labelGadget]; nlinarith⟩
  · have hc : c' ≠ c := by
      intro h; subst h
      fin_cases k
      · exact hj0 rfl
      · exact hj1 rfl
    fin_cases k
    · refine ⟨Sum.inr (c', 0), fun h => hc (by simpa using h), ?_⟩
      simp [wcspInstance]; linarith
    · refine ⟨Sum.inr (c', 1), fun h => hc (by simpa using h), ?_⟩
      simp [wcspInstance]

lemma dom_of_lt [Nonempty L] (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) (hM : 1 + ε < M) (c : ι)
    (mi : ℝ) (hmi : mi < M / (1 + ε)) :
    (W d L ι cl η M K ε).PacingDominated (Sum.inr (c, 0)) mi := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hLM : M / (1 + ε) ≤ M := div_le_self hM0.le (by linarith)
  refine ⟨(mi + M / (1 + ε)) / 2, by linarith, ?_, ?_⟩
  · rw [IM]; linarith
  intro mo hmo j hj i' hi'
  have hm'L : (mi + M / (1 + ε)) / 2 < M / (1 + ε) := by linarith
  by_cases hj0 : j = Sum.inr (c, 0)
  · -- the clause item: every competing bid is at most `1 < 1 + ε`
    subst hj0
    rw [vCC]
    rcases i' with p | ⟨c', a⟩
    · rw [vL_clause]
      have := (hmo (Sum.inl p) Sum.inl_ne_inr)
      rw [IM] at this
      split_ifs
      · have : mo (Sum.inl p) * (1 / M) ≤ 1 := by
          rw [mul_one_div, div_le_one hM0]; exact this.2
        linarith
      · simp; linarith
    · by_cases hc : c' = c
      · subst hc
        fin_cases a
        · exact absurd rfl hi'
        · simp only [Fin.mk_one]; rw [vIC]; simp; linarith
      · rw [vO d L ι cl η M K ε c c' hc]; simp; linarith
  by_cases hj1 : j = Sum.inr (c, 1)
  · -- the incumbent clause item: the hypothesis is impossible
    exfalso
    subst hj1
    have hne : (Sum.inr (c, 1) : (Fin d × L) ⊕ (ι × Fin 2)) ≠ Sum.inr (c, 0) := by simp
    have h1 := hj _ hne
    have hmo1 := (hmo _ hne).1
    rw [vII, vCI] at h1
    have : (mi + M / (1 + ε)) / 2 * ((1 + ε) / M) < 1 := by
      have := mul_lt_mul_of_pos_right hm'L (div_pos h1e hM0)
      have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
      linarith
    nlinarith
  · -- any other item: `C` bids `0` there but somebody else bids positively
    exfalso
    obtain ⟨w, hw, hwpos⟩ := witness d L ι cl η M K ε hη hK hε (by linarith) c j hj0 hj1
    have h1 := hj w hw
    have hC0 : (W d L ι cl η M K ε).val (Sum.inr (c, 0)) j = 0 := by
      rcases j with q | ⟨c', k⟩
      · rfl
      · have hc : c ≠ c' := by
          intro h; subst h
          fin_cases k
          · exact hj0 rfl
          · exact hj1 rfl
        exact vC_other d L ι cl η M K ε c c' hc k
    rw [hC0, mul_zero] at h1
    have := (hmo w hw).1
    nlinarith

lemma lt_of_dom (hε : 0 < ε) (hM : 1 + ε < M) (c : ι) (mi : ℝ)
    (hd : (W d L ι cl η M K ε).PacingDominated (Sum.inr (c, 0)) mi) : mi < M / (1 + ε) := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  obtain ⟨m', hm', hm'M, h⟩ := hd
  by_contra hge
  push_neg at hge
  have hm'pos : 0 < m' := by
    have : 0 < M / (1 + ε) := div_pos hM0 h1e
    linarith
  have hge' : 1 ≤ m' * ((1 + ε) / M) := by
    have := mul_le_mul_of_nonneg_right (le_trans hge hm'.le) (div_pos h1e hM0).le
    have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
    linarith
  have hne : (Sum.inr (c, 1) : (Fin d × L) ⊕ (ι × Fin 2)) ≠ Sum.inr (c, 0) := by simp
  have hrhs : 0 ≤ m' * ((1 + ε) / M) := by positivity
  have := h (fun _ => 1) (fun i' _ => ⟨le_rfl, by rw [IM]; linarith⟩) (Sum.inr (c, 1))
    (fun i' hi' => by
      rw [vCI]
      rcases i' with p | ⟨c', a⟩
      · rw [vL_inc]; simp; exact hrhs
      · by_cases hc : c' = c
        · subst hc
          fin_cases a
          · exact absurd rfl hi'
          · simp only [Fin.mk_one]; rw [vII]; linarith
        · rw [vO d L ι cl η M K ε c c' hc]; simp; exact hrhs) _ hne
  rw [vII, vCI] at this
  have : (1 + ε) / M < 1 := by rw [div_lt_one hM0]; exact hM
  linarith

end WCM

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε μ : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hM : 1 + ε < M) (c : ι) :
    (wcspInstance d L ι cl η M K ε).msafe μ (Sum.inr (c, 0)) = (1 - μ) * (M / (1 + ε)) ∧
      (wcspInstance d L ι cl η M K ε).msafe μ (Sum.inr (c, 0)) * ((1 + ε) / M) = 1 - μ := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hL : 1 < M / (1 + ε) := by rw [one_lt_div h1e]; exact hM
  have hset : {mi | 1 ≤ mi ∧ (wcspInstance d L ι cl η M K ε).PacingDominated (Sum.inr (c, 0)) mi} =
      Set.Ico 1 (M / (1 + ε)) := by
    ext mi
    constructor
    · rintro ⟨h1, hd⟩; exact ⟨h1, WCM.lt_of_dom d L ι cl η M K ε hε hM c mi hd⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, WCM.dom_of_lt d L ι cl η M K ε hη hK hε hM c mi h2⟩
  have key : (wcspInstance d L ι cl η M K ε).msafe μ (Sum.inr (c, 0)) =
      (1 - μ) * (M / (1 + ε)) := by
    unfold Instance.msafe
    rw [hset, csSup_Ico hL]
  refine ⟨key, ?_⟩
  rw [key]; field_simp
