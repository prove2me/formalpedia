-- Prove2me | solution 1 for NullConeJT.ads_cap_clock_from_width
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:23:30.855458+00:00
-- url     : https://prove2.me/submissions/f28317f4-0d44-479e-a5f3-ea95f620b0d8

import Theorems.hex_ec.hex_40.Thm_NullConeJT_ads_proper_distance
import Theorems.hex_e2.hex_bf.Thm_NullConeJT_ads_tip_affine_parameter
import Theorems.hex_23.hex_9d.Thm_XerothNullConeClock_jt_capped_clock_strictMonoOn
import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set NullConeJT

theorem solution (L ε : ℝ) (radius : 0 < L) (capPos : 0 < ε) (capInterior : ε < 1) :
    let angle := fun w : ℝ => Real.arctan (Real.sinh (w / (2 * L)))
    let reading := fun w => capClock L (angle (ε * w)) (angle w)
    (∀ w > 0,
      0 < angle (ε * w) ∧ angle (ε * w) < angle w ∧ angle w < Real.pi / 2 ∧
      diamondWidth L (angle w) = w ∧
      properDistance L (angle (ε * w) - angle w) (angle (ε * w)) = ε * w / 2) ∧
    (∀ w,
      reading w = L * (Real.sinh (w / (2 * L)) - Real.sinh ((ε * w / 2) / L)) /
        Real.cosh ((ε * w / 2) / L)) ∧
    (∀ w,
      let τ := angle (ε * w) - angle w
      let uc := tipAffine L (angle (ε * w))
      let scale := deriv (distanceInAffine L τ) uc
      0 < scale ∧ HasDerivAt (fun t => distanceInAffine L τ (uc + t / scale)) 1 0) ∧
    StrictMonoOn reading (Ici 0) ∧ reading 0 = 0 := by
  let angle : ℝ → ℝ := fun w => Real.arctan (Real.sinh (w / (2 * L)))
  let reading : ℝ → ℝ := fun w => capClock L (angle (ε * w)) (angle w)
  have refPos : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
  have refDomain : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have proper := NullConeJT.ads_proper_distance L (Real.pi / 4) radius refPos refDomain
  have affine := NullConeJT.ads_tip_affine_parameter L (Real.pi / 4) radius refPos refDomain
  have denom : 0 < 2 * L := mul_pos (by norm_num) radius
  have strip (w : ℝ) : |angle w| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have anglePos (w : ℝ) (hw : 0 < w) : 0 < angle w :=
    Real.arctan_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hw denom))
  have angleStrict : StrictMono angle := by
    intro a b hab
    have htan : Real.tan (angle a) < Real.tan (angle b) := by
      simpa only [angle, Real.tan_arctan] using
        Real.sinh_lt_sinh.mpr (div_lt_div_of_pos_right hab denom)
    by_contra h
    exact (not_lt_of_ge (Real.strictMonoOn_tan.monotoneOn
      (abs_lt.mp (strip b)) (abs_lt.mp (strip a)) (le_of_not_gt h))) htan
  have lengthAt (τ w : ℝ) : properDistance L τ (angle w) = w / 2 := by
    rw [((proper τ).1 _ (strip w)).2.2.1]
    simp only [angle, Real.tan_arctan, Real.arsinh_sinh]
    field_simp [radius.ne']
  have affineAt (w : ℝ) : tipAffine L (angle w) = L * Real.sinh (w / (2 * L)) := by
    simp only [tipAffine, angle, Real.tan_arctan]
  have capDistance (w : ℝ) :
      distanceInAffine L (angle (ε * w) - angle w) (tipAffine L (angle (ε * w))) = ε * w / 2 := by
    rw [distanceInAffine,
      (affine.1 (angle (ε * w) - angle w) (angle (ε * w)) (strip (ε * w))).1, lengthAt]
  have capDerivative (w : ℝ) :
      HasDerivAt (distanceInAffine L (angle (ε * w) - angle w))
        (Real.cosh ((ε * w / 2) / L))⁻¹ (tipAffine L (angle (ε * w))) := by
    have h := (affine.2.1 (angle (ε * w) - angle w) (tipAffine L (angle (ε * w)))).2.2.2
    rw [capDistance w] at h
    exact h
  have formula (w : ℝ) :
      reading w = L * (Real.sinh (w / (2 * L)) - Real.sinh ((ε * w / 2) / L)) /
        Real.cosh ((ε * w / 2) / L) := by
    have quotient : ε * w / 2 / L = (ε * w) / (2 * L) := by ring
    change capClock L (angle (ε * w)) (angle w) = _
    rw [capClock, (capDerivative w).deriv, affineAt w, affineAt (ε * w), quotient]
    ring
  refine ⟨?_, formula, ?_, ?_, ?_⟩
  · intro w hw
    have hcorner := anglePos w hw
    have hdomain := (abs_lt.mp (strip w)).2
    have hwidth := (NullConeJT.ads_proper_distance L (angle w) radius hcorner hdomain 0).2
    refine ⟨anglePos (ε * w) (mul_pos capPos hw), angleStrict ?_, hdomain, ?_, lengthAt _ _⟩
    · simpa only [one_mul] using mul_lt_mul_of_pos_right capInterior hw
    · rw [hwidth, lengthAt]
      ring
  · intro w
    let τ := angle (ε * w) - angle w
    let uc := tipAffine L (angle (ε * w))
    let scale := deriv (distanceInAffine L τ) uc
    have hscale : scale = (Real.cosh ((ε * w / 2) / L))⁻¹ := (capDerivative w).deriv
    have scalePos : 0 < scale := by rw [hscale]; exact inv_pos.mpr (Real.cosh_pos _)
    refine ⟨scalePos, ?_⟩
    let reset : ℝ → ℝ := fun t => uc + t / scale
    have inner : HasDerivAt reset scale⁻¹ 0 := by
      simpa [reset] using (((hasDerivAt_id (0 : ℝ)).div_const scale).const_add uc)
    have outer : HasDerivAt (distanceInAffine L τ) scale (reset 0) := by
      rw [show reset 0 = uc by simp [reset], hscale]
      exact capDerivative w
    have composed := outer.comp 0 inner
    simpa [reset, Function.comp_def, mul_inv_cancel₀ scalePos.ne'] using composed
  · have mono := XerothNullConeClock.jt_capped_clock_strictMonoOn L ε radius capPos capInterior
    apply mono.congr
    intro w hw
    change _ = reading w
    rw [formula w, show ε * w / 2 / L = ε * (w / (2 * L)) by ring]
    ring
  · change reading 0 = 0
    rw [formula]
    simp
