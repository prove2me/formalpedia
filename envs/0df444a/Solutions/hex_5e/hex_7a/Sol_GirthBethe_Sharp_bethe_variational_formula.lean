-- Prove2me | solution 1 for GirthBethe.Sharp.bethe_variational_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.18313+00:00
-- url     : https://prove2.me/submissions/58123bfc-7de3-4ea6-9e52-d272df2ce0f5

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent

open Finset GirthBethe.Sharp

namespace GBx_UP

variable {n : ℕ}

lemma inc_self {L R : Type*} {E : Finset (L × R)} (e : Edge E) : Inc (Sum.inl e.1.1) e.1 := rfl

lemma fracPM_le_one {L R : Type*} [Fintype L] [Fintype R] {E : Finset (L × R)} {p : Edge E → ℝ}
    (hp : p ∈ fracPM E) (e : Edge E) : p e ≤ 1 := by
  have h := hp.2 (Sum.inl e.1.1)
  have : p (⟨e, inc_self e⟩ : IncEdge E (Sum.inl e.1.1)).1 ≤ ∑ f : IncEdge E (Sum.inl e.1.1), p f.1 :=
    Finset.single_le_sum (f := fun f : IncEdge E (Sum.inl e.1.1) => p f.1)
      (fun f _ => hp.1 f.1) (Finset.mem_univ _)
  simpa [h] using this

lemma supp_pos (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (e : Edge (supportEdges A)) : 0 < A e.1.1 e.1.2 := by
  have h := e.2
  simp only [supportEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (hA _ _) (Ne.symm h)

/-- the variational objective -/
noncomputable def fobj (A : Matrix (Fin n) (Fin n) ℝ) (q : Edge (supportEdges A) → ℝ) : ℝ :=
  ∑ e : Edge (supportEdges A), q e * Real.log (A e.1.1 e.1.2) + betheEntropy (supportEdges A) q

lemma factor_eq (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (a / x) ^ x * (1 - x) ^ (1 - x) =
      Real.exp (x * Real.log a + (-(x * Real.log x) + (1 - x) * Real.log (1 - x))) := by
  have h2 : (1 - x) ^ (1 - x) = Real.exp ((1 - x) * Real.log (1 - x)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hx1) with h | h
    · rw [← h]; simp
    · rw [Real.rpow_def_of_pos h]; ring_nf
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h; simp
  · rw [Real.rpow_def_of_pos (div_pos ha h), h2, ← Real.exp_add, Real.log_div ha.ne' h.ne']
    congr 1; ring

lemma obj_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : Edge (supportEdges A) → ℝ) (hp : p ∈ fracPM (supportEdges A)) :
    betheObjective A p = Real.exp (fobj A p) := by
  unfold betheObjective fobj betheEntropy
  rw [← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  exact factor_eq _ _ (supp_pos A hA e) (hp.1 e) (fracPM_le_one hp e)

lemma fobj_cont (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (fobj A) := by
  have : fobj A = fun q => ∑ e : Edge (supportEdges A), (q e * Real.log (A e.1.1 e.1.2)) +
      ∑ e : Edge (supportEdges A), (Real.negMulLog (q e) - Real.negMulLog (1 - q e)) := by
    funext q; unfold fobj betheEntropy; congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Real.negMulLog]; ring
  rw [this]
  refine Continuous.add (continuous_finsetSum _ fun e _ => ?_) (continuous_finsetSum _ fun e _ => ?_)
  · exact (continuous_apply e).mul continuous_const
  · exact (Real.continuous_negMulLog.comp (continuous_apply e)).sub
      (Real.continuous_negMulLog.comp (continuous_const.sub (continuous_apply e)))

lemma fracPM_compact {L R : Type*} [Fintype L] [Fintype R] (E : Finset (L × R)) :
    IsCompact (fracPM E) := by
  have hsub : fracPM E ⊆ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
    intro p hp e _
    -- need p e ≤ 1
    have h := hp.2 (Sum.inl e.1.1)
    have : p (⟨e, rfl⟩ : IncEdge E (Sum.inl e.1.1)).1 ≤ ∑ f : IncEdge E (Sum.inl e.1.1), p f.1 :=
      Finset.single_le_sum (f := fun f : IncEdge E (Sum.inl e.1.1) => p f.1)
        (fun f _ => hp.1 f.1) (Finset.mem_univ _)
    exact ⟨hp.1 e, by simpa [h] using this⟩
  refine (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : Edge E → ℝ | ∀ e, 0 ≤ p e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have h2 : IsClosed {p : Edge E → ℝ | ∀ v : L ⊕ R, ∑ e : IncEdge E v, p e.1 = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq
      (continuous_finsetSum _ fun e _ => continuous_apply _) continuous_const
  exact h1.inter h2

end GBx_UP

open GBx_UP in
theorem solution (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hPM : (fracPM (supportEdges A)).Nonempty) :
    IsGreatest
      ((fun q => ∑ e : Edge (supportEdges A), q e * Real.log (A e.1.1 e.1.2) +
          betheEntropy (supportEdges A) q) '' fracPM (supportEdges A))
      (Real.log (bethe A)) := by
  obtain ⟨p0, hp0, hmax⟩ := (fracPM_compact (supportEdges A)).exists_isMaxOn hPM
    (fobj_cont A).continuousOn
  have hG : IsGreatest (betheObjective A '' fracPM (supportEdges A)) (Real.exp (fobj A p0)) := by
    refine ⟨⟨p0, hp0, obj_eq A hA p0 hp0⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [obj_eq A hA p hp]
    exact Real.exp_le_exp.mpr (hmax hp)
  have hb : bethe A = Real.exp (fobj A p0) := by
    unfold bethe; rw [if_pos hPM]; exact hG.csSup_eq
  rw [hb, Real.log_exp]
  refine ⟨⟨p0, hp0, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hmax hp
