-- Prove2me | solution 1 for SelectiveDisclosure.LP.lpVal_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:28:29.789097+00:00
-- url     : https://prove2.me/submissions/7fd7f00a-19f3-47b4-ad4b-07910085aee1

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace LP

namespace LPConc

variable {Θ A : Type*} [Fintype Θ] [Fintype A]
variable (E : Environment Θ A)

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem lpObj_add (v : ℝ) (J J' : Θ → Option A → ℝ) :
    lpObj E v (J + J') = lpObj E v J + lpObj E v J' := by
  unfold lpObj; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lpObj_smul (v c : ℝ) (J : Θ → Option A → ℝ) : lpObj E v (c • J) = c * lpObj E v J := by
  unfold lpObj; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; congr 1
  ext; ring

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem convex_jointSet (b : Θ → ℝ) : Convex ℝ (jointSet E b) := by
  intro J hJ J' hJ' c d hc hd hcd
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hJ.1 θ o)) (mul_nonneg hd (hJ'.1 θ o))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hJ.2.1 θ, hJ'.2.1 θ]
    rw [← add_mul, hcd, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hJ.2.2 a a'
    have h2 := hJ'.2.2 a a'
    have e1 : ∑ θ, c * J θ (some a) * (E.ur θ a - E.ur θ a') =
        c * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    have e2 : ∑ θ, d * J' θ (some a) * (E.ur θ a - E.ur θ a') =
        d * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
    exact add_nonneg (mul_nonneg hc h1) (mul_nonneg hd h2)

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

/-- an optimal joint exists -/
theorem exists_opt (v : ℝ) {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    ∃ J ∈ jointSet E b, lpObj E v J = lpVal E v b := by
  obtain ⟨J, hJ, hmax⟩ := (isCompact_jointSet E b).exists_isMaxOn ⟨_, concealJ_mem E hb⟩
    (continuous_lpObj E v).continuousOn
  refine ⟨J, hJ, le_antisymm (le_lpVal E hJ) (csSup_le ⟨_, _, concealJ_mem E hb, rfl⟩ ?_)⟩
  rintro _ ⟨J', hJ', rfl⟩
  exact hmax hJ'

theorem lpVal_concave' (v : ℝ) : ConcaveOn ℝ (stdSimplex ℝ Θ) (lpVal E v) := by
  refine ⟨convex_stdSimplex ℝ Θ, fun b1 hb1 b2 hb2 c d hc hd hcd => ?_⟩
  obtain ⟨J1, hJ1, h1⟩ := exists_opt E v hb1.1
  obtain ⟨J2, hJ2, h2⟩ := exists_opt E v hb2.1
  have hmem : c • J1 + d • J2 ∈ jointSet E (c • b1 + d • b2) := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc (hJ1.1 θ o)) (mul_nonneg hd (hJ2.1 θ o))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hJ1.2.1 θ, hJ2.2.1 θ]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have e1 : ∑ θ, c * J1 θ (some a) * (E.ur θ a - E.ur θ a') =
          c * ∑ θ, J1 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      have e2 : ∑ θ, d * J2 θ (some a) * (E.ur θ a - E.ur θ a') =
          d * ∑ θ, J2 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      rw [e1, e2]
      exact add_nonneg (mul_nonneg hc (hJ1.2.2 a a')) (mul_nonneg hd (hJ2.2.2 a a'))
  have := le_lpVal (v := v) E hmem
  rw [lpObj_add, lpObj_smul, lpObj_smul, h1, h2] at this
  simpa [smul_eq_mul] using this

end LPConc

end LP

end SelectiveDisclosure

theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] (E : SelectiveDisclosure.Environment Θ A)
    (v : ℝ) : ConcaveOn ℝ (stdSimplex ℝ Θ) (SelectiveDisclosure.LP.lpVal E v) :=
  SelectiveDisclosure.LP.LPConc.lpVal_concave' E v
