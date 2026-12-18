-- Prove2me | solution 1 for SFTvsICL.lemma_d_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:57.939349+00:00
-- url     : https://prove2.me/submissions/95b0b4c9-09a5-47b1-b467-cc23fbb033dc

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma zeta_pos (t : UserType) (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, hm, hp, hτ⟩ := ht
  unfold UserType.zeta
  have : 0 ≤ 2 * t.sigbar ^ 2 / t.piv := by positivity
  nlinarith [sq_nonneg t.m, mul_pos hm hm]

/-- The errors (4.1) of a feasible type are non-negative. -/
lemma err41_nonneg (α : ℝ) (t : UserType) (ht : IsFeasibleType t) (a : Alg) (N : ℝ≥0) :
    0 ≤ err41 α t a N := by
  have hz := zeta_pos t ht
  obtain ⟨hd, hr0, hrd, hsb, hst, hm, hp, hτ⟩ := ht
  have hdr : 0 ≤ t.d - t.r := by linarith
  have hs : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg N.2 α
  cases a with
  | ICL =>
    simp only [err41]
    exact_mod_cast (by positivity : (0:ℝ) ≤ t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * (N : ℝ) ^ α +
      t.sigt ^ 2 * t.piv ^ 2 * t.zeta) / (t.sigbar ^ 2 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv) ^ 2 +
      (t.d - t.r) * t.tau)
  | SFT =>
    simp only [err41]
    split_ifs
    · exact le_top
    · exact_mod_cast (by positivity : (0:ℝ) ≤ 2 * t.r * t.sigt ^ 2 * t.zeta /
        ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) + 2 * (t.d - t.r) * t.sigt ^ 2 / (N : ℝ) ^ α)

/-- The ICL error at `Ñ = 0`. -/
noncomputable def E0 (t : UserType) : ℝ :=
  t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * 0 + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) /
    (t.sigbar ^ 2 * 0 + t.sigt ^ 2 * t.piv) ^ 2 + (t.d - t.r) * t.tau

lemma err41_ICL_zero (α : ℝ) (hα : 0 < α) (t : UserType) :
    err41 α t .ICL 0 = ((E0 t : ℝ) : EReal) := by
  simp only [err41, E0, NNReal.coe_zero, Real.zero_rpow hα.ne']

@[fun_prop] lemma continuous_d : Continuous UserType.d := by unfold UserType.d; fun_prop
@[fun_prop] lemma continuous_r : Continuous UserType.r := by unfold UserType.r; fun_prop
@[fun_prop] lemma continuous_sigbar : Continuous UserType.sigbar := by
  unfold UserType.sigbar; fun_prop
@[fun_prop] lemma continuous_sigt : Continuous UserType.sigt := by unfold UserType.sigt; fun_prop
@[fun_prop] lemma continuous_m : Continuous UserType.m := by unfold UserType.m; fun_prop
@[fun_prop] lemma continuous_piv : Continuous UserType.piv := by unfold UserType.piv; fun_prop
@[fun_prop] lemma continuous_tau : Continuous UserType.tau := by unfold UserType.tau; fun_prop

lemma E0_continuousOn (S : Set UserType) (hS : ∀ t ∈ S, IsFeasibleType t) :
    ContinuousOn E0 S := by
  have hpi : ∀ t ∈ S, t.piv ≠ 0 := fun t ht => (hS t ht).2.2.2.2.2.2.1.ne'
  have hz : ContinuousOn UserType.zeta S := by
    unfold UserType.zeta
    apply ContinuousOn.add _ (by fun_prop)
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht; exact hpi t ht
  unfold E0
  apply ContinuousOn.add
  · apply ContinuousOn.div
    · apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.add (by fun_prop)
      apply ContinuousOn.mul (by fun_prop) hz
    · fun_prop
    · intro t ht
      have := hS t ht
      have : 0 < t.sigt := this.2.2.2.2.1
      have : 0 < t.piv := (hS t ht).2.2.2.2.2.2.1
      positivity
  · fun_prop

/-- Best responses have demand at most `E_ICL(t, 0)/H`. -/
lemma demand_le (α : ℝ) (hα : 0 < α) (T : Measure UserType) (RI RS p : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (t : UserType) (ht : IsFeasibleType t) (R : ℝ≥0)
    (x : Action) (hx : x ∈ (game41 α T RI RS p h menu).BR t R) :
    rates RI RS x.1 * (x.2 : ℝ) * (p + h R) ≤ E0 t := by
  have h3 := hx.2 (Alg.ICL, 0) hmenu
  simp only [LSCG.cost, game41, NNReal.coe_zero, mul_zero, zero_mul, EReal.coe_zero,
    add_zero] at h3
  rw [err41_ICL_zero α hα] at h3
  have hn := err41_nonneg α t ht x.1 x.2
  have : ((rates RI RS x.1 * (x.2 : ℝ) * (p + h R) : ℝ) : EReal) ≤ (E0 t : EReal) := by
    calc ((rates RI RS x.1 * (x.2 : ℝ) * (p + h R) : ℝ) : EReal)
        = 0 + ((rates RI RS x.1 * (x.2 : ℝ) * (p + h R) : ℝ) : EReal) := by rw [zero_add]
      _ ≤ err41 α t x.1 x.2 + ((rates RI RS x.1 * (x.2 : ℝ) * (p + h R) : ℝ) : EReal) := by
          gcongr
      _ ≤ _ := h3
  exact_mod_cast this

end SFTvsICL

open SFTvsICL MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    ∃ Rbar : ℝ, ∀ t ∈ S, ∀ R : ℝ≥0, ∀ x ∈ (game41 α T RI RS p h Set.univ).BR t R,
      rates RI RS x.1 * (x.2 : ℝ) ≤ Rbar := by
  obtain ⟨M, hM⟩ := hS.1.exists_bound_of_continuousOn (E0_continuousOn S hS.2.1)
  refine ⟨M / p, fun t ht R x hx => ?_⟩
  have h1 := demand_le α hα T RI RS p h Set.univ (Set.mem_univ _) t (hS.2.1 t ht) R x hx
  have h2 : E0 t ≤ M := (le_abs_self _).trans (hM t ht)
  have hD : 0 ≤ rates RI RS x.1 * (x.2 : ℝ) := by
    obtain ⟨a, N⟩ := x
    cases a <;> simp only [rates]
    · exact mul_nonneg hRI.le N.2
    · exact mul_nonneg (hRI.trans hRS).le N.2
  have hH : p ≤ p + h R := by linarith [hh.1 R]
  rw [le_div_iff₀ hp]
  calc rates RI RS x.1 * (x.2 : ℝ) * p ≤ rates RI RS x.1 * (x.2 : ℝ) * (p + h R) :=
        mul_le_mul_of_nonneg_left hH hD
    _ ≤ M := h1.trans h2
