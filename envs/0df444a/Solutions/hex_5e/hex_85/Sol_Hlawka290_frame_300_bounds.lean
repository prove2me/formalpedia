-- Prove2me | solution 1 for Hlawka290.frame_300_bounds
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-04T12:03:42.012406+00:00
-- url     : https://prove2.me/submissions/b46e395c-a217-40e1-b30c-dcd156845011

import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_a8.hex_96.Def_Hlawka290RealMissionGeometry

set_option Elab.async false

section

open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

/-- Differentiate a positive power sum raised to the reciprocal exponent. -/
theorem hasDerivAt_reciprocal_power {f : ℝ → ℝ} {d p : ℝ}
    (hf : HasDerivAt f d p) (hFp : 0 < f p) (hp : p ≠ 0) :
    HasDerivAt (fun x ↦ f x ^ (1 / x))
      (f p ^ (1 / p) * (p * d / f p - Real.log (f p)) / p ^ 2) p := by
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(p ^ 2)⁻¹) p := by
    simpa only [one_div] using hasDerivAt_inv hp
  apply (hf.rpow hinv hFp).congr_deriv
  rw [Real.rpow_sub hFp, Real.rpow_one]
  field_simp
  ring

theorem hasDerivAt_cyclicA_exponent {p t : ℝ} (hp : p ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun x ↦ cyclicA x t)
      (cyclicA p t * (p * (t ^ p * Real.log t) / (t ^ p + 2) - Real.log (t ^ p + 2)) / p ^ 2) p := by
  have h := (hasDerivAt_id p).const_rpow ht
  have h' := h.congr_deriv (by simp [mul_comm] : Real.log t * 1 * t ^ p = t ^ p * Real.log t)
  exact hasDerivAt_reciprocal_power (h'.add_const 2) (by positivity) hp

theorem hasDerivAt_cyclicB_exponent {p t : ℝ} (hp : p ≠ 0) (ht : t ≠ 1) :
    HasDerivAt (fun x ↦ cyclicB x t)
      (cyclicB p t * (p * (2 * (|1 - t| ^ p * Real.log |1 - t|) + 2 ^ p * Real.log 2) /
        (2 * |1 - t| ^ p + 2 ^ p) - Real.log (2 * |1 - t| ^ p + 2 ^ p)) / p ^ 2) p := by
  have ht' : 0 < |(1:ℝ) - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht))
  have h₁ := (hasDerivAt_id p).const_rpow ht'
  have h₂ := (hasDerivAt_id p).const_rpow (by norm_num : (0:ℝ) < 2)
  have h₁' := h₁.congr_deriv (by simp [mul_comm] :
    Real.log |1-t| * 1 * |1-t| ^ p = |1-t| ^ p * Real.log |1-t|)
  have h₂' := h₂.congr_deriv (by simp [mul_comm] : Real.log 2 * 1 * 2 ^ p = 2 ^ p * Real.log 2)
  exact hasDerivAt_reciprocal_power ((h₁'.const_mul 2).add h₂') (by positivity) hp

theorem hasDerivAt_cyclic_uniform_exponent {p t : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (3:ℝ)^(1/x)*|2-t|/3)
      (-(3:ℝ)^(1/p)*|2-t|/3*Real.log 3/p^2) p := by
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(p ^ 2)⁻¹) p := by
    simpa only [one_div] using hasDerivAt_inv hp
  have h := (hinv.const_rpow (by norm_num : (0:ℝ)<3)).mul_const |2-t|
  exact (h.div_const 3).congr_deriv (by ring)

theorem hasDerivAt_affine_inverse {a c s p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c - s * (1 / a - 1 / x)) (-s / p ^ 2) p := by
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(p ^ 2)⁻¹) p := by
    simpa only [one_div] using hasDerivAt_inv hp
  exact ((hinv.const_sub (1 / a)).const_mul s).const_sub c |>.congr_deriv (by ring)

theorem hasDerivAt_envelope_root {q : ℝ → ℝ} {d p : ℝ}
    (hq : HasDerivAt q d p) (hq₀ : 0 < q p) (hp : p ≠ 0) :
    HasDerivAt (fun x ↦ scalarEnvelopeRoot x (q x))
      (scalarEnvelopeRoot p (q p) * (p * ((d * p * q p ^ (p - 1) + q p ^ p * Real.log (q p)) / 2) /
        ((1 + q p ^ p) / 2) - Real.log ((1 + q p ^ p) / 2)) / p ^ 2) p := by
  have h := hq.rpow (hasDerivAt_id p) hq₀
  simp only [id_eq, one_mul] at h
  exact hasDerivAt_reciprocal_power ((h.const_add 1).div_const 2) (by positivity) hp

theorem hasDerivAt_envelope {q m : ℝ → ℝ} {dq dm p : ℝ}
    (hq : HasDerivAt q dq p) (hm : HasDerivAt m dm p) (hM : m p ≠ 1) :
    HasDerivAt (fun x ↦ (1 - q x) / (2 * (1 - m x)))
      ((-dq * (1 - m p) + (1 - q p) * dm) / (2 * (1 - m p)^2)) p := by
  have hD : 2 * (1 - m p) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hM))
  apply ((hq.const_sub 1).div ((hm.const_sub 1).const_mul 2) hD).congr_deriv
  field_simp [sub_ne_zero.mpr (Ne.symm hM)]
  ring

theorem hasDerivAt_normalized_cyclic_ratio {b c : ℝ → ℝ} {db dc p : ℝ}
    (hb : HasDerivAt b db p) (hc : HasDerivAt c dc p) (hB : b p ≠ 2) :
    HasDerivAt (fun x ↦ (1 - c x) / (2 - b x))
      ((-dc * (2 - b p) + (1 - c p) * db) / (2 - b p)^2) p := by
  have hD : 2 - b p ≠ 0 := sub_ne_zero.mpr (Ne.symm hB)
  apply ((hc.const_sub 1).div (hb.const_sub 2) hD).congr_deriv
  ring

noncomputable def cyclicExponentRateA (p t : ℝ) : ℝ :=
  p * (t ^ p * Real.log t) / (t ^ p + 2) - Real.log (t ^ p + 2)

noncomputable def cyclicExponentRateB (p t : ℝ) : ℝ :=
  p * (2 * (|1-t| ^ p * Real.log |1-t|) + 2 ^ p * Real.log 2) /
    (2 * |1-t| ^ p + 2 ^ p) - Real.log (2 * |1-t| ^ p + 2 ^ p)

noncomputable def normalizedCyclicB (p t : ℝ) : ℝ := cyclicB p t / cyclicA p t

noncomputable def normalizedCyclicC (p t : ℝ) : ℝ := (3:ℝ)^(1/p)*|2-t|/3/cyclicA p t

noncomputable def scaledCyclicExponentRate (p t : ℝ) : ℝ :=
  let b := normalizedCyclicB p t
  let c := normalizedCyclicC p t
  let u := cyclicExponentRateA p t
  let v := cyclicExponentRateB p t
  (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2

theorem cyclicRatio_eq_normalized {p t : ℝ} (ht : 0<t) :
    cyclicRatio p t=(1-normalizedCyclicC p t)/(2-normalizedCyclicB p t) := by
  have hA : 0<cyclicA p t := by
    unfold cyclicA
    exact Real.rpow_pos_of_pos (by positivity) _
  have hmul : 3*cyclicA p t≠0 := mul_ne_zero (by norm_num) hA.ne'
  rw [← mul_div_mul_left _ _ hmul]
  unfold cyclicRatio normalizedCyclicC normalizedCyclicB
  congr 1 <;> field_simp [hA.ne'] <;> ring

theorem hasDerivAt_cyclicRatio_exponent {p t : ℝ} (hp : p≠0) (ht : 0<t) (ht' : t≠1)
    (hBne : normalizedCyclicB p t≠2) :
    HasDerivAt (fun x ↦ cyclicRatio x t) (scaledCyclicExponentRate p t/p^2) p := by
  have hA₀ (x : ℝ) : 0<cyclicA x t := by
    unfold cyclicA
    exact Real.rpow_pos_of_pos (by positivity) _
  have hA := hasDerivAt_cyclicA_exponent hp ht
  have hB := hasDerivAt_cyclicB_exponent hp ht'
  have hC := hasDerivAt_cyclic_uniform_exponent (t:=t) hp
  change HasDerivAt (fun x ↦ cyclicA x t) (cyclicA p t*cyclicExponentRateA p t/p^2) p at hA
  change HasDerivAt (fun x ↦ cyclicB x t) (cyclicB p t*cyclicExponentRateB p t/p^2) p at hB
  have hNB : HasDerivAt (fun x ↦ normalizedCyclicB x t)
      (normalizedCyclicB p t*(cyclicExponentRateB p t-cyclicExponentRateA p t)/p^2) p := by
    apply (hB.div hA (hA₀ p).ne').congr_deriv
    unfold normalizedCyclicB
    field_simp [(hA₀ p).ne', hp]
  have hNC : HasDerivAt (fun x ↦ normalizedCyclicC x t)
      (-normalizedCyclicC p t*(Real.log 3+cyclicExponentRateA p t)/p^2) p := by
    apply (hC.div hA (hA₀ p).ne').congr_deriv
    unfold normalizedCyclicC
    field_simp [(hA₀ p).ne', hp]
    ring
  have hEq : (fun x ↦ cyclicRatio x t) = fun x ↦ (1-normalizedCyclicC x t)/(2-normalizedCyclicB x t) :=
    funext fun _ ↦ cyclicRatio_eq_normalized ht
  rw [hEq]
  apply (hasDerivAt_normalized_cyclic_ratio hNB hNC hBne).congr_deriv
  unfold scaledCyclicExponentRate
  dsimp only
  field_simp [hp, sub_ne_zero.mpr (Ne.symm hBne)]


noncomputable def scaledEnvelopeExponentRate (p q s : ℝ) : ℝ :=
  let M := (1+q^p)/2
  let m := scalarEnvelopeRoot p q
  let rate := (p*(q^p*Real.log q)-s*q^(p-1))/(2*M)-Real.log M
  (s*(1-m)+(1-q)*m*rate)/(2*(1-m)^2)

private theorem envelope_rate_algebra (p q s m M : ℝ) (hp : p≠0) (hM : M≠0) (hm : 1-m≠0) :
    (-(-s/p^2)*(1-m)+(1-q)*(m*(p*((-s/p^2*p*q^(p-1)+q^p*Real.log q)/2)/M-Real.log M)/p^2)) /
      (2*(1-m)^2) =
    ((s*(1-m)+(1-q)*m*((p*(q^p*Real.log q)-s*q^(p-1))/(2*M)-Real.log M))/(2*(1-m)^2))/p^2 := by
  field_simp [hp,hM,hm]
  ring

theorem hasDerivAt_affineEnvelope {a q s p : ℝ} (hp : p≠0) (hq : 0<affineScalarQ a q s p)
    (hm : scalarEnvelopeRoot p (affineScalarQ a q s p)≠1) :
    HasDerivAt (fun x ↦ scalarEnvelope x (affineScalarQ a q s x))
      (scaledEnvelopeExponentRate p (affineScalarQ a q s p) s/p^2) p := by
  have h := hasDerivAt_affine_inverse (a:=a) (c:=q) (s:=s) hp
  have hm' := hasDerivAt_envelope_root h hq hp
  apply (hasDerivAt_envelope h hm' hm).congr_deriv
  exact envelope_rate_algebra p (affineScalarQ a q s p) s (scalarEnvelopeRoot p (affineScalarQ a q s p))
    ((1+affineScalarQ a q s p^p)/2) hp (by positivity) (sub_ne_zero.mpr (Ne.symm hm))


end HlawkaSchatten.MiddlePrimal
end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
























end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6












end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'


/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)




end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open Set

namespace HlawkaSchatten.MiddlePrimal

private theorem strict_positive_of_nonnegative_rate {f rate : ℝ → ℝ} {a b p : ℝ}
    (hp : p∈Icc a b) (h₀ : 0<f a)
    (hD : ∀ x∈Icc a b, HasDerivAt f (rate x) x) (hRate : ∀ x∈Icc a b, 0≤rate x) : 0<f p := by
  have hM : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hD x (interior_subset hx)).deriv]
      exact hRate x (interior_subset hx)
  exact h₀.trans_le (hM ⟨le_rfl,hp.1.trans hp.2⟩ hp hp.1)

theorem affine_frame_scalar_bounds_of_rates {a b k q ks qs t p : ℝ}
    (ha : 1<a) (ht : t∈Icc (1/2:ℝ) 2) (ht₁ : t≠1) (hp : p∈Icc a b)
    (hStartK : k<cyclicRatio a t) (hStartQ : scalarEnvelope a q<cyclicRatio a t)
    (hRates : ∀ x∈Icc a b,
      0<affineScalarQ a q qs x ∧
      normalizedCyclicB x t<2 ∧ scalarEnvelopeRoot x (affineScalarQ a q qs x)<1 ∧
      ks≤scaledCyclicExponentRate x t ∧
      scaledEnvelopeExponentRate x (affineScalarQ a q qs x) qs≤scaledCyclicExponentRate x t) :
    affineFrameK a k ks p<cyclicConstant p ∧ scalarEnvelope p (affineScalarQ a q qs p)<cyclicConstant p := by
  have ht₀ : 0<t := (by norm_num : (0:ℝ)<1/2).trans_le ht.1
  have hx₀ {x : ℝ} (hx : x∈Icc a b) : 0<x := (zero_lt_one.trans ha).trans_le hx.1
  have hR (x : ℝ) (hx : x∈Icc a b) :=
    hasDerivAt_cyclicRatio_exponent (hx₀ hx).ne' ht₀ ht₁ (hRates x hx).2.1.ne
  have hE (x : ℝ) (hx : x∈Icc a b) :=
    hasDerivAt_affineEnvelope (hx₀ hx).ne' (hRates x hx).1 (hRates x hx).2.2.1.ne
  have hK (x : ℝ) (hx : x∈Icc a b) : HasDerivAt (affineFrameK a k ks) (ks/x^2) x := by
    convert hasDerivAt_affine_inverse (a:=a) (c:=k) (s:=-ks) (hx₀ hx).ne' using 1
    · funext y
      unfold affineFrameK
      ring
    · ring
  have baseK : 0<cyclicRatio a t-affineFrameK a k ks a := by
    simpa [affineFrameK] using sub_pos.mpr hStartK
  have baseQ : 0<cyclicRatio a t-scalarEnvelope a (affineScalarQ a q qs a) := by
    simpa [affineScalarQ] using sub_pos.mpr hStartQ
  have stepK (x : ℝ) (hx : x∈Icc a b) :
      HasDerivAt (fun y ↦ cyclicRatio y t-affineFrameK a k ks y)
        ((scaledCyclicExponentRate x t-ks)/x^2) x := by
    rw [sub_div]
    exact (hR x hx).sub (hK x hx)
  have stepQ (x : ℝ) (hx : x∈Icc a b) :
      HasDerivAt (fun y ↦ cyclicRatio y t-scalarEnvelope y (affineScalarQ a q qs y))
        ((scaledCyclicExponentRate x t-scaledEnvelopeExponentRate x (affineScalarQ a q qs x) qs)/x^2) x := by
    rw [sub_div]
    exact (hR x hx).sub (hE x hx)
  have K := strict_positive_of_nonnegative_rate hp baseK stepK (fun x hx ↦
    div_nonneg (sub_nonneg.mpr (hRates x hx).2.2.2.1) (sq_nonneg x))
  have Q := strict_positive_of_nonnegative_rate hp baseQ stepQ (fun x hx ↦
    div_nonneg (sub_nonneg.mpr (hRates x hx).2.2.2.2) (sq_nonneg x))
  have hC := cyclicRatio_le_constant (ha.trans_le hp.1) ht
  exact ⟨(sub_pos.mp K).trans_le hC,(sub_pos.mp Q).trans_le hC⟩


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower300RateCell0 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(961/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(3:ℚ), (961/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/961:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(0:ℚ), (1/2883:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(0:ℚ), (162591051/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(131363502699/156250000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(837915142321/1250000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6703321138568,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6703321138568,6706111737772)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(481630467/250000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19265218680,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19265218680,19390962232)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(79999999999999/10000000000000:ℚ), (40086737303841/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,80173474607682)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,80173474607682)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(593920926879/1000000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (131363502699/156250000000:ℚ) (5939209268790,5942430102270)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5961312828394,5964522592855)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(3337915142321/1250000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(481630467/125000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(80038530437359/10000000000000:ℚ), (40106128266073/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1593920926879/1000000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1593920926879/2000000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13868850523159/10000000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337915142321/1250000000000:ℚ) (13868850523159,13873576275929)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13869333119594,13874059539692)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(1998878436271/1000000000000:ℚ), (20017672424019/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80038530437359/10000000000000:ℚ) (19988784362710,20003210354435)) (right:=powerIntervalFromScaled (40106128266073/5000000000000:ℚ) (20003220958928,20017672424019)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9271405846781/10000000000000:ℚ), (1855407286161/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1593920926879/2000000000000:ℚ) (9271405846781,9272135722021)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9277036430805)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(450228362901/312500000000:ℚ), (14433548325143/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7208500416147/5000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14417000832294,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14417000832294,14422495703076)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16214800836081/10000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5404933612027/10000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895711703243/10000000000000:ℚ), (487332532539/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5566451674857/10000000000000:ℚ), (174771637099/312500000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(144592713839/2000000000000:ℚ), (728594153219/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-223294398799/2500000000000:ℚ), (-892805919209/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2682323965573/10000000000000:ℚ), (-2678417757627/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1004490771637/10000000000000:ℚ), (-31341348283/312500000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9822028518889/10000000000000:ℚ), (9823073502541/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨3337915142321, 2500000000000, 1⟩ ⟨6676527934443, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5413782137089/5000000000000:ℚ), (-2164990332789/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-10092241661/2500000000000:ℚ), (-4010718813/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-10092241661/1250000000000:ℚ), (-4010718813/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(55451774444791/10000000000000:ℚ), (27786008940007/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(55371036511503/10000000000000:ℚ), (27745901751877/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(166113109534509/10000000000000:ℚ), (41662205599303/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4141838584679/2000000000000:ℚ), (2602634341963/1250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10399615281/5000000000:ℚ), (20820912347923/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨80038530437359, 80000000000000, 3⟩ ⟨40106128266073, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-6982464033/625000000000:ℚ), (2730521713/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(158558612503/10000000000000:ℚ), (161171222737/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(61769864237/10000000000000:ℚ), (1570879603/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34383896423/10000000000000:ℚ), (8785446397/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(762667467461/1250000000000:ℚ), (6104288296757/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1098798481001/1250000000000:ℚ), (1762130802437/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10713232239417/10000000000000:ℚ), (5424704223941/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(376693865961/400000000000:ℚ), (9559038407117/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1181466318181/1250000000000:ℚ), (1918836038541/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3098538424851/10000000000000:ℚ), (3127820813749/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(6043652183591/2000000000000:ℚ), (15481783468873/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-433722445963/2500000000000:ℚ), (-861260125623/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨131363502699, 78125000000, -1⟩ ⟨841767, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-103477893119/1000000000000:ℚ), (-1023040824187/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-310757047773/1000000000000:ℚ), (-3069122472561/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(2:ℚ), (641/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(176609451861/250000000000:ℚ), (1771429205723/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (131363502699/156250000000:ℚ) (7064378074440,7068209087019)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (7081903695909,7085716822892)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(529828355583/250000000000:ℚ), (5314287617169/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-12182360473203/5000000000000:ℚ), (-24262256695881/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1593920926879/1000000000000:ℚ), (1995565324107/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15286028645169/10000000000000:ℚ), (-3799402167331/2500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2269502081483/10000000000000:ℚ), (-281704188993/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1593920926879, 1000000000000, -1⟩ ⟨1995565324107, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-521295805329/400000000000:ℚ), (-12928106587841/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(433778141517/2000000000000:ℚ), (2185782459657/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(158233/1000000:ℚ), (24886497301/156250000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1467042361353/10000000000000:ℚ), (738793414709/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1925649540463/10000000000000:ℚ), (-474152000411/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(121620583561/5000000000000:ℚ), (289174458013/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(26133816119/5000000000000:ℚ), (53084944011/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(26133816119/2500000000000:ℚ), (53084944011/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(183284486141/80000000000:ℚ), (5532572370913/2000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (131363502699/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14433548325143/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1855407286161/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (6043652183591/2000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(5532572370913/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(131363502699/156250000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14433548325143/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1855407286161/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(6043652183591/2000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (5532572370913/2000000000000 : ℝ)≤(6043652183591/2000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell1 (p : ℝ) (ha : (961/320 : ℝ)≤p) (hb : p≤(481/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(961/320:ℚ), (481/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/481:ℚ), (320/961:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/2883:ℚ), (1/1443:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(10405827263/10000000000000:ℚ), (20790020791/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8396879979209/10000000000000:ℚ), (8407264172737/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1675132925153/2500000000000:ℚ), (6703321138571/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6700531700612,6703321138571)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6700531700612,6703321138571)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(9570145267/5000000000000:ℚ), (19265218683/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19140290534,19265218683)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19140290534,19265218683)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(80173474607679/10000000000000:ℚ), (16069465076671/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80173474607679,80347325383355)) (right:=powerIntervalFromScaled (2:ℚ) (80173474607679,80347325383355)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2956988111263/5000000000000:ℚ), (1187841853759/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8396879979209/10000000000000:ℚ) (5913976222526,5917206225603)) (right:=powerIntervalFromScaled (8407264172737/10000000000000:ℚ) (5935990181026,5939209268795)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6675132925153/2500000000000:ℚ), (26703321138571/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(9570145267/2500000000000:ℚ), (19265218683/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(80211755188747/10000000000000:ℚ), (80385855820721/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7956988111263/5000000000000:ℚ), (3187841853759/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7956988111263/10000000000000:ℚ), (3984802317199/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13863654436019/10000000000000:ℚ), (6934425261581/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6675132925153/2500000000000:ℚ) (13863654436019,13868368093929)) (right:=powerIntervalFromScaled (26703321138571/10000000000000:ℚ) (13864136199958,13868850523162)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(799550735229/400000000000:ℚ), (250220327497/125000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80211755188747/10000000000000:ℚ) (19988768380725,20003179327437)) (right:=powerIntervalFromScaled (80385855820721/10000000000000:ℚ) (20003189832915,20017626199760)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4633622692909/5000000000000:ℚ), (4636432068563/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7956988111263/10000000000000:ℚ) (9267245385818,9267978499312)) (right:=powerIntervalFromScaled (3984802317199/5000000000000:ℚ) (9272135722019,9272864137126)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7206353672693/5000000000000:ℚ), (7219462333017/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14411519472347/10000000000000:ℚ), (14417000832297/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14411519472347,14417000832297)) (right:=powerIntervalFromScaled (3:ℚ) (14411519472347,14417000832297)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(4052158987637/2500000000000:ℚ), (3242960167217/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2701439325091/5000000000000:ℚ), (5404933612029/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(12174041211/31250000000:ℚ), (779727111199/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2780537666983/5000000000000:ℚ), (2793646327307/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(363567931437/5000000000000:ℚ), (366377307091/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-223201479803/2500000000000:ℚ), (-892434397889/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-335499724329/1250000000000:ℚ), (-67002301279/250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-100522260183/1000000000000:ℚ), (-5018274763/50000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(613811491309/625000000000:ℚ), (2455507129723/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6675132925153, 5000000000000, 1⟩ ⟨26703321138571, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5413625560361/5000000000000:ℚ), (-1353079851693/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-40107188137/10000000000000:ℚ), (-7969421433/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-40107188137/5000000000000:ℚ), (-7969421433/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(55572017880003/10000000000000:ℚ), (5569252205501/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(55491803503729/10000000000000:ℚ), (1390320696017/250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(10415551399821/625000000000:ℚ), (33437212739209/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20731112544077/10000000000000:ℚ), (4168617512549/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(20820849845633/10000000000000:ℚ), (20842531450869/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨80211755188747, 80000000000000, 3⟩ ⟨80385855820721, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-13927363349/1250000000000:ℚ), (2779714639/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(158871765959/10000000000000:ℚ), (80742036569/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(61891565633/10000000000000:ℚ), (62956754927/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17209182951/5000000000000:ℚ), (35175781437/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1220272888801/2000000000000:ℚ), (19075958789/31250000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4396859006949/5000000000000:ℚ), (1101745327547/1250000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(167394061043/156250000000:ℚ), (5424744418917/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1884180697617/2000000000000:ℚ), (4781349453343/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9455321853987/10000000000000:ℚ), (9597874688123/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(773138971751/2500000000000:ℚ), (3121783920831/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(6057640178677/2000000000000:ℚ), (31035412257081/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-174724887189/1000000000000:ℚ), (-34697795677/200000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8396879979209, 5000000000000, -1⟩ ⟨8407264172737, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1037727669483/10000000000000:ℚ), (-1026009693039/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-194979300399/625000000000:ℚ), (-3081235359407/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(641/320:ℚ), (321/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3521531948277/5000000000000:ℚ), (1766094518611/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8396879979209/10000000000000:ℚ) (7043063896554,7046910567084)) (right:=powerIntervalFromScaled (8407264172737/10000000000000:ℚ) (7060549138298,7064378074444)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(10564595844831/5000000000000:ℚ), (5298283555833/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-6078200757429/2500000000000:ℚ), (-24210427049069/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7956988111263/5000000000000:ℚ), (3984802317199/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3819410480723/2500000000000:ℚ), (-15189227169797/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2285345427229/10000000000000:ℚ), (-1134751040739/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7956988111263, 5000000000000, -1⟩ ⟨3984802317199, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-6504069920707/5000000000000:ℚ), (-1612985217821/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1090703794311/5000000000000:ℚ), (1099131921273/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1592735827263/10000000000000:ℚ), (1603120020791/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1476027374603/10000000000000:ℚ), (1486551414831/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-966863434279/5000000000000:ℚ), (-1904648269067/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(3870011251/156250000000:ℚ), (293615573479/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(52872656307/10000000000000:ℚ), (53692932461/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(52872656307/5000000000000:ℚ), (53692932461/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(461291102407/200000000000:ℚ), (27766296795659/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8396879979209/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7219462333017/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4636432068563/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (6057640178677/2000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(27766296795659/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8396879979209/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7219462333017/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4636432068563/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(6057640178677/2000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (27766296795659/10000000000000 : ℝ)≤(6057640178677/2000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell2 (p : ℝ) (ha : (481/160 : ℝ)≤p) (hb : p≤(963/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(481/160:ℚ), (963/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/963:ℚ), (160/481:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/1443:ℚ), (1/963:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(2079002079/1000000000000:ℚ), (3894080997/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1048314669003/1250000000000:ℚ), (839687997921/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(334887171171/500000000000:ℚ), (1340106340123/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6697743423420,6700531700615)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6697743423420,6700531700615)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(2377021563/1250000000000:ℚ), (19140290537/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19016172504,19140290537)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19016172504,19140290537)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(10043415672919/1250000000000:ℚ), (40260776571359/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80347325383352,80521553142718)) (right:=powerIntervalFromScaled (2:ℚ) (80347325383352,80521553142718)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2944411680859/5000000000000:ℚ), (5913976222531/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1048314669003/1250000000000:ℚ) (5888823361718,5892062364377)) (right:=powerIntervalFromScaled (839687997921/1000000000000:ℚ) (5910747982604,5913976222531)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1334887171171/500000000000:ℚ), (5340106340123/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(2377021563/625000000000:ℚ), (19140290537/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(2009633943209/250000000000:ℚ), (5034989607737/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7944411680859/5000000000000:ℚ), (15913976222531/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7944411680859/10000000000000:ℚ), (3978494055633/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3464617807749/2500000000000:ℚ), (6931827218011/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1334887171171/500000000000:ℚ) (13858471230996,13863172838991)) (right:=powerIntervalFromScaled (5340106340123/2000000000000:ℚ) (13858952164758,13863654436022)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988752670213/10000000000000:ℚ), (20017580311607/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2009633943209/250000000000:ℚ) (19988752670213,20003148603681)) (right:=powerIntervalFromScaled (5034989607737/625000000000:ℚ) (20003159011072,20017580311607)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1157887904897/1250000000000:ℚ), (1158588768507/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7944411680859/10000000000000:ℚ) (9263103239176,9263839564696)) (right:=powerIntervalFromScaled (3978494055633/5000000000000:ℚ) (9267978499310,9268710148056)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14418097884981/10000000000000:ℚ), (14444291854383/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7203025786929/5000000000000:ℚ), (288230389447/200000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14406051573858,14411519472350)) (right:=powerIntervalFromScaled (3:ℚ) (14406051573858,14411519472350)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8101243102559/5000000000000:ℚ), (16208635950553/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5400828735039/10000000000000:ℚ), (1080575730037/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(155826986599/400000000000:ℚ), (3898610864163/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5555708145617/10000000000000:ℚ), (5581902115019/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(91411231493/1250000000000:ℚ), (92112095103/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-892434397891/10000000000000:ℚ), (-89206303117/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1342834883077/5000000000000:ℚ), (-1340882243727/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1005953845447/10000000000000:ℚ), (-1004386173849/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9819939528637/10000000000000:ℚ), (4910491930473/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1334887171171, 1000000000000, 1⟩ ⟨5340106340123, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10826937706393/10000000000000:ℚ), (-5412162851243/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-39847107173/10000000000000:ℚ), (-1237147273/312500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-39847107173/5000000000000:ℚ), (-1237147273/156250000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(55692522054999/10000000000000:ℚ), (13953321883797/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(55612827840653/10000000000000:ℚ), (13933527527429/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(167186063695963/10000000000000:ℚ), (167724837611427/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(830121195479/400000000000:ℚ), (10432549058139/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(20842469487989/10000000000000:ℚ), (1304009432131/625000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨2009633943209, 2000000000000, 3⟩ ⟨5034989607737, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-111121027121/10000000000000:ℚ), (22628628289/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(1243634221/78125000000:ℚ), (40449296049/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(15503341847/2500000000000:ℚ), (6307842601/1000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34452817033/10000000000000:ℚ), (8802439989/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101389135837/10000000000000:ℚ), (244173013401/400000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1759408515897/2000000000000:ℚ), (8817265671321/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2142640935073/2000000000000:ℚ), (5424783167341/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1178056471149/1250000000000:ℚ), (597896929947/625000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(378356183449/400000000000:ℚ), (2400390159777/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3086589299927/10000000000000:ℚ), (1557881561083/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(607164551049/200000000000:ℚ), (31107347645297/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-439899384503/2500000000000:ℚ), (-109203054493/625000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1048314669003, 625000000000, -1⟩ ⟨839687997921, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1040621800103/10000000000000:ℚ), (-20578479951/200000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-626324245937/2000000000000:ℚ), (-1546601383817/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(321/160:ℚ), (643/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1755443622941/2500000000000:ℚ), (3521531948279/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1048314669003/1250000000000:ℚ) (7021774491764,7025636646366)) (right:=powerIntervalFromScaled (839687997921/1000000000000:ℚ) (7039219325795,7043063896558)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(5266330868823/2500000000000:ℚ), (10564595844837/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-24260812919359/10000000000000:ℚ), (-12079263121463/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7944411680859/5000000000000:ℚ), (3978494055633/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15269106067233/10000000000000:ℚ), (-759034885597/500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-460232689453/2000000000000:ℚ), (-285668178403/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7944411680859, 5000000000000, -1⟩ ⟨3978494055633, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12983760640009/10000000000000:ℚ), (-515181370587/400000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(274233694479/1250000000000:ℚ), (276336285309/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(160312002079/1000000000000:ℚ), (201685330997/1250000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(185623328217/1250000000000:ℚ), (1495490299301/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-970854404279/5000000000000:ℚ), (-15300748903/80000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(126080373637/5000000000000:ℚ), (298096669597/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(10695696951/2000000000000:ℚ), (13575420903/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(10695696951/1000000000000:ℚ), (13575420903/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(23218501757307/10000000000000:ℚ), (27217490383/9765625000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1048314669003/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14444291854383/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1158588768507/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (607164551049/200000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(27217490383/9765625000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1048314669003/1250000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14444291854383/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1158588768507/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(607164551049/200000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (27217490383/9765625000 : ℝ)≤(607164551049/200000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell3 (p : ℝ) (ha : (963/320 : ℝ)≤p) (hb : p≤(241/80 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(963/320:ℚ), (241/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(80/241:ℚ), (320/963:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/963:ℚ), (1/723:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(1246105919/400000000000:ℚ), (20746887967/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4188088112033/5000000000000:ℚ), (335460694081/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6694956306507/10000000000000:ℚ), (6697743423423/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6694956306507,6697743423423)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6694956306507,6697743423423)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(9446429667/5000000000000:ℚ), (19016172507/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18892859334,19016172507)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18892859334,19016172507)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(16104310628543/2000000000000:ℚ), (80696158703233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80521553142715,80696158703233)) (right:=powerIntervalFromScaled (2:ℚ) (80521553142715,80696158703233)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(732968824131/1250000000000:ℚ), (5888823361723/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4188088112033/5000000000000:ℚ) (5863750593048,5866998426438)) (right:=powerIntervalFromScaled (335460694081/400000000000:ℚ) (5885586139619,5888823361723)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26694956306507/10000000000000:ℚ), (26697743423423/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(9446429667/2500000000000:ℚ), (19016172507/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(80559338861383/10000000000000:ℚ), (80734191048247/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1982968824131/1250000000000:ℚ), (15888823361723/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1982968824131/2500000000000:ℚ), (3972205840431/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13853300861047/10000000000000:ℚ), (13858471231/10000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26694956306507/10000000000000:ℚ) (13853300861047,13857990463850)) (right:=powerIntervalFromScaled (26697743423423/10000000000000:ℚ) (13853780966942,13858471231000)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994368614139/5000000000000:ℚ), (5004383689111/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80559338861383/10000000000000:ℚ) (19988737228278,20003118180164)) (right:=powerIntervalFromScaled (80734191048247/10000000000000:ℚ) (20003128490388,20017534756444)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9258979363919/10000000000000:ℚ), (2316143605229/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1982968824131/2500000000000:ℚ) (9258979363919,9259718875385)) (right:=powerIntervalFromScaled (3972205840431/5000000000000:ℚ) (9263839564694,9264574420916)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14423479253299/10000000000000:ℚ), (7224824955881/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14400597087689/10000000000000:ℚ), (14406051573861/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14400597087689,14406051573861)) (right:=powerIntervalFromScaled (3:ℚ) (14400597087689,14406051573861)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16196351544523/10000000000000:ℚ), (8101243102561/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2699391924087/5000000000000:ℚ), (5400828735041/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895656135647/10000000000000:ℚ), (487323273097/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2775175044119/5000000000000:ℚ), (5576520746701/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(183856394771/2500000000000:ℚ), (741020636081/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-223015757793/2500000000000:ℚ), (-445845909493/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1343669940703/5000000000000:ℚ), (-33542938347/125000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-503342251351/5000000000000:ℚ), (-1005116809013/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4909447760949/5000000000000:ℚ), (9819939528639/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26694956306507, 20000000000000, 1⟩ ⟨26697743423423, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10826624031341/10000000000000:ℚ), (-10824012330911/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-4948589093/1250000000000:ℚ), (-39331993901/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-4948589093/625000000000:ℚ), (-39331993901/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(55813287535177/10000000000000:ℚ), (55934314887169/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(55734110109689/10000000000000:ℚ), (55855650899367/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(33544967522269/2000000000000:ℚ), (21033143541793/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1038747248431/500000000000:ℚ), (5221776603203/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(20864089485973/10000000000000:ℚ), (10442885367249/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨80559338861383, 80000000000000, 3⟩ ⟨80734191048247, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-55412882939/5000000000000:ℚ), (23016926839/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(7974942767/500000000000:ℚ), (162110555771/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(62135269443/10000000000000:ℚ), (31600098657/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34487249823/10000000000000:ℚ), (550683143/156250000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(762676726903/1250000000000:ℚ), (6104343864353/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8800361557967/10000000000000:ℚ), (2205140794523/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10713186565033/10000000000000:ℚ), (542482047909/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(36828091879/39062500000:ℚ), (3062398193/3200000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9462478770847/10000000000000:ℚ), (9605238074277/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(15403193051/50000000000:ℚ), (3109758363839/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3803542616397/1250000000000:ℚ), (311793731419/100000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-885967902399/5000000000000:ℚ), (-175959753801/1000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4188088112033, 2500000000000, -1⟩ ⟨335460694081, 200000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1043461696277/10000000000000:ℚ), (-1031784110703/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-628685672007/2000000000000:ℚ), (-1552512654073/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(643/320:ℚ), (161/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(7000510061143/10000000000000:ℚ), (7021774491769/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4188088112033/5000000000000:ℚ) (7000510061143,7004387526591)) (right:=powerIntervalFromScaled (335460694081/400000000000:ℚ) (7017914460283,7021774491769)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(21001530183429/10000000000000:ℚ), (21065323475307/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-12104375917671/5000000000000:ℚ), (-964262219663/400000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1982968824131/1250000000000:ℚ), (3972205840431/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15260421357073/10000000000000:ℚ), (-15172020572427/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-57923901007/250000000000:ℚ), (-2301163447261/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1982968824131, 1250000000000, -1⟩ ⟨3972205840431, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3239814477453/2500000000000:ℚ), (-12855064532147/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(551569184313/2500000000000:ℚ), (2223061908243/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(64539305919/400000000000:ℚ), (811911887967/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(373480063541/2500000000000:ℚ), (75220181093/500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-974797726807/5000000000000:ℚ), (-384088825463/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(128340641819/5000000000000:ℚ), (4728402827/156250000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(54085078237/10000000000000:ℚ), (5491115831/1000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(54085078237/5000000000000:ℚ), (5491115831/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(11686207846359/5000000000000:ℚ), (27976087933343/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4188088112033/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7224824955881/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2316143605229/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3803542616397/1250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(27976087933343/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4188088112033/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7224824955881/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2316143605229/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(3803542616397/1250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (27976087933343/10000000000000 : ℝ)≤(3803542616397/1250000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell4 (p : ℝ) (ha : (241/80 : ℝ)≤p) (hb : p≤(193/64 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(241/80:ℚ), (193/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(64/193:ℚ), (80/241:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/723:ℚ), (1/579:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(41493775933/10000000000000:ℚ), (51813471503/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8365856528497/10000000000000:ℚ), (8376176224067/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(669217034939/1000000000000:ℚ), (669495630651/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6692170349390,6694956306510)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6692170349390,6694956306510)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(1173146613/625000000000:ℚ), (18892859337/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18770345808,18892859337)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18770345808,18892859337)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(8069615870323/1000000000000:ℚ), (40435571442069/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80696158703230,80871142884138)) (right:=powerIntervalFromScaled (2:ℚ) (80696158703230,80871142884138)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5838757822229/10000000000000:ℚ), (5863750593053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8365856528497/10000000000000:ℚ) (5838757822229,5842014318657)) (right:=powerIntervalFromScaled (8376176224067/10000000000000:ℚ) (5860504557588,5863750593053)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(2669217034939/1000000000000:ℚ), (2669495630651/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(1173146613/312500000000:ℚ), (18892859337/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(40366849697423/5000000000000:ℚ), (20227232150703/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15838757822229/10000000000000:ℚ), (15863750593053/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3959689455557/5000000000000:ℚ), (7931875296527/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13848143279353/10000000000000:ℚ), (277066017221/200000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2669217034939/1000000000000:ℚ) (13848143279353,13852820921474)) (right:=powerIntervalFromScaled (2669495630651/1000000000000:ℚ) (13848622559682,13853300861050)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988722052049/10000000000000:ℚ), (4003497906237/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40366849697423/5000000000000:ℚ) (19988722052049,20003088053915)) (right:=powerIntervalFromScaled (20227232150703/2500000000000:ℚ) (20003098267880,20017489531185)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9254873717149/10000000000000:ℚ), (1157557114133/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3959689455557/5000000000000:ℚ) (9254873717149,9255616388628)) (right:=powerIntervalFromScaled (7931875296527/10000000000000:ℚ) (9259718875383,9260456913064)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14428851471961/10000000000000:ℚ), (14454998859689/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14395155964943/10000000000000:ℚ), (3600149271923/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14395155964943,14400597087692)) (right:=powerIntervalFromScaled (3:ℚ) (14395155964943,14400597087692)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16190231913771/10000000000000:ℚ), (1012271971533/625000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5396743971257/10000000000000:ℚ), (337423990511/625000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895637599577/10000000000000:ℚ), (3898561517793/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5545001140311/10000000000000:ℚ), (5571148528039/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(92442885867/1250000000000:ℚ), (745126282851/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-222922954747/2500000000000:ℚ), (-445660380637/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-672252035409/2500000000000:ℚ), (-2685103793337/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-503707286901/5000000000000:ℚ), (-10058468583/100000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9817851840661/10000000000000:ℚ), (98188955219/100000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨2669217034939, 2000000000000, 1⟩ ⟨2669495630651, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5413155047851/5000000000000:ℚ), (-10823698698961/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9832998477/2500000000000:ℚ), (-195384699/50000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9832998477/1250000000000:ℚ), (-195384699/25000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(27967157443579/5000000000000:ℚ), (28027802339403/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(27927825449671/5000000000000:ℚ), (27988725399603/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(168265148334267/10000000000000:ℚ), (42201750016589/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20796857805433/10000000000000:ℚ), (5227278117183/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(20885709836519/10000000000000:ℚ), (20907390908991/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨40366849697423, 40000000000000, 3⟩ ⟨20227232150703, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-55266551779/5000000000000:ℚ), (23402632213/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(159812790979/10000000000000:ℚ), (162424187721/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(62257271743/10000000000000:ℚ), (63322068781/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(863041607/250000000000:ℚ), (35277665029/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101438482207/10000000000000:ℚ), (6104362400423/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8803674962507/10000000000000:ℚ), (352954206149/400000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10713165595403/10000000000000:ℚ), (2169942545583/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(589470173259/625000000000:ℚ), (1914725871413/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1183255554553/1250000000000:ℚ), (4804453511047/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(614940752921/2000000000000:ℚ), (775942398037/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(6099708213117/2000000000000:ℚ), (31251488786363/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-44606592369/250000000000:ℚ), (-442983951199/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8365856528497, 5000000000000, -1⟩ ⟨8376176224067, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-130780966229/1250000000000:ℚ), (-517295202037/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-126203632411/400000000000:ℚ), (-194793974517/625000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(161/80:ℚ), (129/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6979270804299/10000000000000:ℚ), (1750127515287/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8365856528497/10000000000000:ℚ) (6979270804299,6983163408022)) (right:=powerIntervalFromScaled (8376176224067/10000000000000:ℚ) (6996634742175,7000510061148)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20937812412897/10000000000000:ℚ), (5250382545861/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-24156620993719/10000000000000:ℚ), (-24054516005169/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3959689455557/2500000000000:ℚ), (7931875296527/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7625794037907/5000000000000:ℚ), (-7581598016203/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2332723105567/10000000000000:ℚ), (-92678241611/400000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3959689455557, 2500000000000, -1⟩ ⟨7931875296527, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12934632035539/10000000000000:ℚ), (-12830472926839/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(277328657601/1250000000000:ℚ), (2235378848553/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1623823775933/10000000000000:ℚ), (1634143471503/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(375707099629/2500000000000:ℚ), (756645760381/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-489346724589/2500000000000:ℚ), (-482049977021/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(65310590613/2500000000000:ℚ), (307178940469/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(54692397743/10000000000000:ℚ), (2776065887/500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(54692397743/5000000000000:ℚ), (2776065887/250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(23526311431887/10000000000000:ℚ), (1123296666979/400000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8365856528497/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14454998859689/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1157557114133/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (6099708213117/2000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(1123296666979/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8365856528497/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14454998859689/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1157557114133/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(6099708213117/2000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (1123296666979/400000000000 : ℝ)≤(6099708213117/2000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell5 (p : ℝ) (ha : (193/64 : ℝ)≤p) (hb : p≤(483/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(193/64:ℚ), (483/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/483:ℚ), (64/193:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/579:ℚ), (1/483:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(25906735751/5000000000000:ℚ), (62111801243/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8355558198757/10000000000000:ℚ), (4182928264249/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1672346387897/2500000000000:ℚ), (6692170349393/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6689385551588,6692170349393)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6689385551588,6692170349393)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(9324313369/5000000000000:ℚ), (18770345811/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18648626738,18770345811)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18648626738,18770345811)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(16174228576827/2000000000000:ℚ), (81046506506443/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80871142884135,81046506506443)) (right:=powerIntervalFromScaled (2:ℚ) (80871142884135,81046506506443)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(181682654813/312500000000:ℚ), (2919378911117/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8355558198757/10000000000000:ℚ) (5813844954016,5817109946943)) (right:=powerIntervalFromScaled (4182928264249/5000000000000:ℚ) (5835503141065,5838757822234)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6672346387897/2500000000000:ℚ), (26692170349393/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(9324313369/2500000000000:ℚ), (18770345811/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(80908440137611/10000000000000:ℚ), (16216809439613/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(494182654813/312500000000:ℚ), (7919378911117/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(494182654813/625000000000:ℚ), (7919378911117/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3460749609831/2500000000000:ℚ), (3462035819839/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6672346387897/2500000000000:ℚ) (13842998439324,13847664165053)) (right:=powerIntervalFromScaled (26692170349393/10000000000000:ℚ) (13843476896379,13848143279356)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(156161774521/78125000000:ℚ), (800697785311/400000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80908440137611/10000000000000:ℚ) (19988707138688,20003058221989)) (right:=powerIntervalFromScaled (16216809439613/2000000000000:ℚ) (20003068340598,20017444632775)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9250786256011/10000000000000:ℚ), (1851271516379/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (494182654813/625000000000:ℚ) (9250786256011,9251532061715)) (right:=powerIntervalFromScaled (7919378911117/10000000000000:ℚ) (9255616388626,9256357581895)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14434214562529/10000000000000:ℚ), (14460338719617/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2877945631391/2000000000000:ℚ), (7197577982473/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14389728156955,14395155964946)) (right:=powerIntervalFromScaled (3:ℚ) (14389728156955,14395155964946)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16184127258127/10000000000000:ℚ), (647609276551/400000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2697354543021/5000000000000:ℚ), (5396743971259/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(973904764201/2500000000000:ℚ), (487317107897/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5539661280383/10000000000000:ℚ), (5565785437471/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(148728483621/2000000000000:ℚ), (749213743989/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-222830190319/2500000000000:ℚ), (-89094985797/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1345337274051/5000000000000:ℚ), (-16792316659/62500000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1008144058957/10000000000000:ℚ), (-1006576321921/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4908404242429/5000000000000:ℚ), (9817851840663/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6672346387897, 5000000000000, 1⟩ ⟨26692170349393, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-541299794981/500000000000:ℚ), (-10823384806779/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-39076939807/10000000000000:ℚ), (-2426471227/625000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-39076939807/5000000000000:ℚ), (-2426471227/312500000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(28027802339397/5000000000000:ℚ), (56177157479179/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(2798872539959/500000000000:ℚ), (11219902079983/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(168807000066277/10000000000000:ℚ), (5292199906867/312500000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20818768413709/10000000000000:ℚ), (5232779075079/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2613416317073/1250000000000:ℚ), (5232252858631/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨80908440137611, 80000000000000, 3⟩ ⟨16216809439613, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-22048604163/2000000000000:ℚ), (5946440933/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(160126987061/10000000000000:ℚ), (162738079903/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(6237937423/1000000000000:ℚ), (12688808071/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34556060411/10000000000000:ℚ), (35311591591/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(762682892103/1250000000000:ℚ), (1526095235799/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8806982806227/10000000000000:ℚ), (8827141611219/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2678285446491/2500000000000:ℚ), (1356222707919/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1887009110193/2000000000000:ℚ), (4788627959661/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(591850100711/625000000000:ℚ), (9612567510913/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3068784710137/10000000000000:ℚ), (3097796753597/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(30568827991637/10000000000000:ℚ), (15661847309067/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-89829061517/500000000000:ℚ), (-892131847379/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8355558198757, 5000000000000, -1⟩ ⟨4182928264249, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1048980271193/10000000000000:ℚ), (-6483395299/62500000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-49478268651/156250000000:ℚ), (-3128238231767/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(129/64:ℚ), (323/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3479028459691/5000000000000:ℚ), (6979270804303/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8355558198757/10000000000000:ℚ) (6958056919382,6961964489468)) (right:=powerIntervalFromScaled (4182928264249/5000000000000:ℚ) (6975380370422,6979270804303)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(10437085379073/5000000000000:ℚ), (20937812412909/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-24104421606573/10000000000000:ℚ), (-24002408989913/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(494182654813/312500000000:ℚ), (7919378911117/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15242606511361/10000000000000:ℚ), (-15154224377507/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2348464543029/10000000000000:ℚ), (-1166361552781/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨494182654813, 312500000000, -1⟩ ⟨7919378911117, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12909883405799/10000000000000:ℚ), (-6402879917239/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(446185450863/2000000000000:ℚ), (2247641231967/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(817071735751/5000000000000:ℚ), (1644441801243/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(377927799163/2500000000000:ℚ), (1522154133493/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-393016647781/2000000000000:ℚ), (-1935861052341/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(26584401541/1000000000000:ℚ), (155890089813/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(276502023/50000000000:ℚ), (56132123419/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(276502023/25000000000:ℚ), (56132123419/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(5920050748517/2500000000000:ℚ), (28189683410201/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8355558198757/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14460338719617/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1851271516379/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (30568827991637/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(28189683410201/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8355558198757/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14460338719617/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1851271516379/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(30568827991637/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (28189683410201/10000000000000 : ℝ)≤(30568827991637/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell6 (p : ℝ) (ha : (483/160 : ℝ)≤p) (hb : p≤(967/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(483/160:ℚ), (967/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/967:ℚ), (160/483:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/483:ℚ), (7/2901:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(31055900621/5000000000000:ℚ), (36194415719/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4172640584281/5000000000000:ℚ), (4177779099379/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6686601912617/10000000000000:ℚ), (6689385551591/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6686601912617,6689385551591)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6686601912617,6689385551591)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(18527696973/10000000000000:ℚ), (18648626741/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18527696973,18648626741)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18527696973,18648626741)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(2026162662661/250000000000:ℚ), (5076390649559/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81046506506440,81222250392944)) (right:=powerIntervalFromScaled (2:ℚ) (81046506506440,81222250392944)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2894505946107/5000000000000:ℚ), (5813844954021/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4172640584281/5000000000000:ℚ) (5789011892214,5792285216253)) (right:=powerIntervalFromScaled (4177779099379/5000000000000:ℚ) (5810581793649,5813844954021)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26686601912617/10000000000000:ℚ), (26689385551591/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(18527696973/5000000000000:ℚ), (18648626741/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(40541780950193/5000000000000:ℚ), (40629773823213/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7894505946107/5000000000000:ℚ), (15813844954021/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7894505946107/10000000000000:ℚ), (7906922477011/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13837866294593/10000000000000:ℚ), (13842998439327/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26686601912617/10000000000000:ℚ) (13837866294593,13842520148006)) (right:=powerIntervalFromScaled (26689385551591/10000000000000:ℚ) (13838343930657,13842998439327)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988692485383/10000000000000:ℚ), (20017400058189/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40541780950193/5000000000000:ℚ) (19988692485383,20003028681475)) (right:=powerIntervalFromScaled (40629773823213/5000000000000:ℚ) (20003038705620,20017400058189)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4623358468843/5000000000000:ℚ), (9252276384843/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7894505946107/10000000000000:ℚ) (9246716937686,9247465851971)) (right:=powerIntervalFromScaled (7906922477011/10000000000000:ℚ) (9251532061713,9252276384843)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2887913709301/2000000000000:ℚ), (2893133902589/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7192156807649/5000000000000:ℚ), (7194864078479/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14384313615298,14389728156958)) (right:=powerIntervalFromScaled (3:ℚ) (14384313615298,14389728156958)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(25884860037/16000000000:ℚ), (16184127258131/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(8628286679/16000000000:ℚ), (1348677271511/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(486950063421/1250000000000:ℚ), (779702444177/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1106866097411/2000000000000:ℚ), (1112086290699/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(747723615157/10000000000000:ℚ), (376641531157/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-222737464493/2500000000000:ℚ), (-55661194313/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-134616955103/500000000000:ℚ), (-2688435685317/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1008872958377/10000000000000:ℚ), (-251826300021/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9815765454423/10000000000000:ℚ), (9816808484861/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26686601912617, 20000000000000, 1⟩ ⟨26689385551591, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5412840721619/5000000000000:ℚ), (-10823070654507/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-38823539639/10000000000000:ℚ), (-1542871307/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-38823539639/5000000000000:ℚ), (-1542871307/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(219442021403/39062500000:ℚ), (3518685866163/625000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(5609951039989/1000000000000:ℚ), (28110915146629/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(169350397019667/10000000000000:ℚ), (1061845896359/62500000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20840676809639/10000000000000:ℚ), (838124716949/400000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(20928951583153/10000000000000:ℚ), (10475316154033/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨40541780950193, 40000000000000, 3⟩ ⟨40629773823213, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-109955498427/10000000000000:ℚ), (6041585143/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(160441443443/10000000000000:ℚ), (6522089287/400000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(62501576847/10000000000000:ℚ), (31783055989/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34590438223/10000000000000:ℚ), (17672750421/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1220297555823/2000000000000:ℚ), (763049936579/1250000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8810285102219/10000000000000:ℚ), (8830422563541/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(133913939451/125000000000:ℚ), (1084984778381/1000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2359639971449/2500000000000:ℚ), (1916174813623/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9473150324019/10000000000000:ℚ), (9616219568957/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1531440696997/5000000000000:ℚ), (1545919897451/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(30639201745313/10000000000000:ℚ), (31395990676667/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1808888433907/10000000000000:ℚ), (-898290615169/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4172640584281, 2500000000000, -1⟩ ⟨4177779099379, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-525829844693/5000000000000:ℚ), (-41601720431/400000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-397248015483/1250000000000:ℚ), (-3139629838777/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(323/160:ℚ), (647/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6936868603089/10000000000000:ℚ), (6958056919387/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4172640584281/5000000000000:ℚ) (6936868603089,6940790968282)) (right:=powerIntervalFromScaled (4177779099379/5000000000000:ℚ) (6954151542518,6958056919387)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20810605809267/10000000000000:ℚ), (20874170758161/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-962086195281/400000000000:ℚ), (-5987558912011/2500000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7894505946107/5000000000000:ℚ), (7906922477011/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-761673847807/500000000000:ℚ), (-473284559307/312500000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-4617539557/19531250000:ℚ), (-93938581721/400000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7894505946107, 5000000000000, -1⟩ ⟨7906922477011, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2577002482623/2000000000000:ℚ), (-79880785279/62500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2243170845471/10000000000000:ℚ), (1129924593471/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(822220900621/5000000000000:ℚ), (827359415719/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(760284392829/5000000000000:ℚ), (1530991596767/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-246585571609/1250000000000:ℚ), (-388685531741/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(270486272599/10000000000000:ℚ), (316421528237/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(27954530233/5000000000000:ℚ), (56743537197/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(27954530233/2500000000000:ℚ), (56743537197/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(23834103931513/10000000000000:ℚ), (2829787565733/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4172640584281/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2893133902589/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9252276384843/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (30639201745313/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(2829787565733/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4172640584281/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2893133902589/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9252276384843/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(30639201745313/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (2829787565733/1000000000000 : ℝ)≤(30639201745313/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell7 (p : ℝ) (ha : (967/320 : ℝ)≤p) (hb : p≤(121/40 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(967/320:ℚ), (121/40:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(40/121:ℚ), (320/967:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(7/2901:ℚ), (1/363:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(72388831437/10000000000000:ℚ), (826446281/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(83350253719/100000000000:ℚ), (8345281168563/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1670954857999/2500000000000:ℚ), (334330095631/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6683819431996,6686601912620)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6683819431996,6686601912620)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(3681510279/2000000000000:ℚ), (1157981061/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18407551395,18527696976)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18407551395,18527696976)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(81222250392941/10000000000000:ℚ), (10174796921027/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81222250392941,81398375368216)) (right:=powerIntervalFromScaled (2:ℚ) (81222250392941,81398375368216)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5764258539683/10000000000000:ℚ), (5789011892219/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83350253719/100000000000:ℚ) (5764258539683,5767540030591)) (right:=powerIntervalFromScaled (8345281168563/10000000000000:ℚ) (5785740417994,5789011892219)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6670954857999/2500000000000:ℚ), (1334330095631/500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(3681510279/1000000000000:ℚ), (1157981061/312500000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(81259065495731/10000000000000:ℚ), (10179428845271/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15764258539683/10000000000000:ℚ), (15789011892219/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7882129269841/10000000000000:ℚ), (789450594611/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(2766549359803/2000000000000:ℚ), (3459466573649/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6670954857999/2500000000000:ℚ) (13832746799015,13837388823975)) (right:=powerIntervalFromScaled (1334330095631/500000000000:ℚ) (13833223616362,13837866294596)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994339044677/5000000000000:ℚ), (20017355804431/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81259065495731/10000000000000:ℚ) (19988678089354,20002999429488)) (right:=powerIntervalFromScaled (10179428845271/1250000000000:ℚ) (20003009360053,20017355804431)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(288833303731/312500000000:ℚ), (462410663969/500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7882129269841/10000000000000:ℚ) (9242665719392,9243417716761)) (right:=powerIntervalFromScaled (789450594611/1000000000000:ℚ) (9247465851970,9248213279380)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14444913445333/10000000000000:ℚ), (1447099126101/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(575156491671/400000000000:ℚ), (14384313615301/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14378912291775,14384313615301)) (right:=powerIntervalFromScaled (3:ℚ) (14378912291775,14384313615301)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16171962654559/10000000000000:ℚ), (1617803752313/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2695327109093/5000000000000:ℚ), (5392679174377/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895581951309/10000000000000:ℚ), (1949243795441/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(552900873899/1000000000000:ℚ), (5555086554667/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(37589336031/500000000000:ℚ), (23666696269/312500000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-89057910901/1000000000000:ℚ), (-445104257163/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-673500451189/2500000000000:ℚ), (-672524713557/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-100960127227/1000000000000:ℚ), (-1008033493/10000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4907361374643/5000000000000:ℚ), (392630618177/400000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6670954857999, 5000000000000, 1⟩ ⟨1334330095631, 1000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2165073345339/2000000000000:ℚ), (-5411378121143/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-19285891341/5000000000000:ℚ), (-38321658273/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-19285891341/2500000000000:ℚ), (-38321658273/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(56298973858597/10000000000000:ℚ), (14105263597161/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(56221830293233/10000000000000:ℚ), (28172205536049/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(169895343417363/10000000000000:ℚ), (170441843493097/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20862583009297/10000000000000:ℚ), (4195023471001/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10475286486619/5000000000000:ℚ), (2621531690827/1250000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨81259065495731, 80000000000000, 3⟩ ⟨10179428845271, 10000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-109670517319/10000000000000:ℚ), (24544381767/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(80378079993/5000000000000:ℚ), (40841661099/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(3131193977/500000000000:ℚ), (12737656719/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(8656199431/2500000000000:ℚ), (35379392789/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(3050756204559/5000000000000:ℚ), (6104418048691/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8813581863533/10000000000000:ℚ), (138026531619/156250000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10713085724967/10000000000000:ℚ), (5424955554231/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2360516451201/2500000000000:ℚ), (2396120957881/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(296146581329/312500000000:ℚ), (9619863224313/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1528496881791/5000000000000:ℚ), (617179732597/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(30709662362539/10000000000000:ℚ), (3933547125167/1250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-227648165971/1250000000000:ℚ), (-361777686781/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨83350253719, 50000000000, -1⟩ ⟨8345281168563, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1054286352039/10000000000000:ℚ), (-1042690060247/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1594608107459/5000000000000:ℚ), (-196929939113/625000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(647/320:ℚ), (81/40:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6915706050657/10000000000000:ℚ), (6936868603093/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83350253719/100000000000:ℚ) (6915706050657,6919643040362)) (right:=powerIntervalFromScaled (8345281168563/10000000000000:ℚ) (6932948454498,6936868603093)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20747118151971/10000000000000:ℚ), (20810605809279/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23999822024197/10000000000000:ℚ), (-23897997177779/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7882129269841/5000000000000:ℚ), (789450594611/500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3806049926767/2500000000000:ℚ), (-15135840887899/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1189935068581/5000000000000:ℚ), (-2364180253179/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7882129269841, 5000000000000, -1⟩ ⟨789450594611, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12860019453889/10000000000000:ℚ), (-12755970750737/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(112768008093/500000000000:ℚ), (71000088807/312500000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1654718831437/10000000000000:ℚ), (16649746281/100000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(305880260371/2000000000000:ℚ), (1539804046543/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-495047749843/2500000000000:ℚ), (-97544991363/500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(34396145311/1250000000000:ℚ), (80275753641/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(5651832733/1000000000000:ℚ), (57355521259/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(5651832733/500000000000:ℚ), (57355521259/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(2398802734661/1000000000000:ℚ), (355087267411/125000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (83350253719/100000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1447099126101/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(462410663969/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (30709662362539/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(355087267411/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(83350253719/100000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1447099126101/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (462410663969/500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(30709662362539/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (355087267411/125000000000 : ℝ)≤(30709662362539/10000000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower300RateCell8 (p : ℝ) (ha : (121/40 : ℝ)≤p) (hb : p≤(969/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(121/40:ℚ), (969/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/969:ℚ), (40/121:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/363:ℚ), (1/323:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(82644628099/10000000000000:ℚ), (46439628483/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4162395371517/5000000000000:ℚ), (8335025371901/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(3340519054621/5000000000000:ℚ), (6683819431999/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6681038109242,6683819431999)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6681038109242,6683819431999)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(18288184919/10000000000000:ℚ), (9203775699/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18288184919,18407551398)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18288184919,18407551398)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(81398375368213/10000000000000:ℚ), (40787441129313/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81398375368213,81574882258626)) (right:=powerIntervalFromScaled (2:ℚ) (81398375368213,81574882258626)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(114791695967/200000000000:ℚ), (720532317461/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4162395371517/5000000000000:ℚ) (5739584798350,5742874293025)) (right:=powerIntervalFromScaled (8335025371901/10000000000000:ℚ) (5760978915812,5764258539688)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(13340519054621/5000000000000:ℚ), (26683819431999/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(18288184919/5000000000000:ℚ), (9203775699/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(81434951738051/10000000000000:ℚ), (40805848680711/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(314791695967/200000000000:ℚ), (1970532317461/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(314791695967/400000000000:ℚ), (1970532317461/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1382763990667/1000000000000:ℚ), (13832746799019/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13340519054621/5000000000000:ℚ) (13827639906670,13832270146824)) (right:=powerIntervalFromScaled (26683819431999/10000000000000:ℚ) (13828115907564,13832746799019)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988663947847/10000000000000:ℚ), (20017311868537/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81434951738051/10000000000000:ℚ) (19988663947847,20002970463174)) (right:=powerIntervalFromScaled (40805848680711/5000000000000:ℚ) (20002980301035,20017311868537)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9238632558389/10000000000000:ℚ), (2311042055753/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (314791695967/400000000000:ℚ) (9238632558389,9239387613486)) (right:=powerIntervalFromScaled (1970532317461/2500000000000:ℚ) (9243417716759,9244168223012)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14450249280399/10000000000000:ℚ), (7238151992547/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7186762069211/5000000000000:ℚ), (7189456145889/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14373524138422,14378912291778)) (right:=powerIntervalFromScaled (3:ℚ) (14373524138422,14378912291778)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16165902598483/10000000000000:ℚ), (16171962654563/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2694317099747/5000000000000:ℚ), (1347663554547/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(779112677733/2000000000000:ℚ), (3898462973127/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2761848007453/5000000000000:ℚ), (5549750719601/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(188957944247/2500000000000:ℚ), (761367441611/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-111276064291/1250000000000:ℚ), (-444919036929/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-53913253149/200000000000:ℚ), (-134588008671/500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1010329000849/10000000000000:ℚ), (-252190300219/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9813680369381/10000000000000:ℚ), (1226840343661/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨13340519054621, 10000000000000, 1⟩ ⟨26683819431999, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10825051750137/10000000000000:ℚ), (-10822441570257/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-958041457/250000000000:ℚ), (-29744653/7812500000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-958041457/125000000000:ℚ), (-29744653/3906250000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(56421054388633/10000000000000:ℚ), (56543399642081/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(56344411072073/10000000000000:ℚ), (56467253330401/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(8522092174651/500000000000:ℚ), (170989901491121/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20884487028643/10000000000000:ℚ), (20997114610093/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10486097351937/5000000000000:ℚ), (20993875087199/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨81434951738051, 80000000000000, 3⟩ ⟨40805848680711, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-27347014639/2500000000000:ℚ), (24919906219/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(5033473017/312500000000:ℚ), (6547252657/400000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(62746282249/10000000000000:ℚ), (15952638787/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(866478473/250000000000:ℚ), (8853316859/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101537026873/10000000000000:ℚ), (1220887322267/2000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8816873103189/10000000000000:ℚ), (8836968004343/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10713053511701/10000000000000:ℚ), (2712492914089/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4722781668017/5000000000000:ℚ), (383523409501/400000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4740111237477/5000000000000:ℚ), (9623498504961/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(762780441627/2500000000000:ℚ), (769993326243/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15390104939627/5000000000000:ℚ), (15770426815799/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-916735967077/5000000000000:ℚ), (-910592663883/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4162395371517, 2500000000000, -1⟩ ⟨8335025371901, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1056860625373/10000000000000:ℚ), (-522642381111/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-400038260151/1250000000000:ℚ), (-3161986405721/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(81/40:ℚ), (649/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3447284727939/5000000000000:ℚ), (3457853025331/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4162395371517/5000000000000:ℚ) (6894569455878,6898520900157)) (right:=powerIntervalFromScaled (8335025371901/10000000000000:ℚ) (6911771300941,6915706050662)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(10341854183817/5000000000000:ℚ), (10373559075993/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11973712116597/5000000000000:ℚ), (-4769138954671/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(314791695967/200000000000:ℚ), (1970532317461/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1901846883193/1250000000000:ℚ), (-945401852921/625000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2395534096707/10000000000000:ℚ), (-2379870137157/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨314791695967, 200000000000, -1⟩ ⟨1970532317461, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12834904928387/10000000000000:ℚ), (-12730895550029/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(566873832741/2500000000000:ℚ), (2284102324833/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1664974628099/10000000000000:ℚ), (837604628483/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(384552220201/2500000000000:ℚ), (309718323603/2000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-496900654753/2500000000000:ℚ), (-489569414891/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(17493294497/625000000000:ℚ), (325824665269/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(5712816751/1000000000000:ℚ), (11593607623/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(5712816751/500000000000:ℚ), (11593607623/1000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(6035496479041/2500000000000:ℚ), (7129247258193/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4162395371517/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7238151992547/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2311042055753/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15390104939627/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(7129247258193/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4162395371517/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7238151992547/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2311042055753/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15390104939627/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (7129247258193/2500000000000 : ℝ)≤(15390104939627/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell9 (p : ℝ) (ha : (969/320 : ℝ)≤p) (hb : p≤(97/32 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(969/320:ℚ), (97/32:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(32/97:ℚ), (320/969:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/323:ℚ), (1/291:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(18575851393/2000000000000:ℚ), (51546391753/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4157288608247/5000000000000:ℚ), (1664958148607/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(3339128971937/5000000000000:ℚ), (1336207621849/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6678257943874,6681038109245)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6678257943874,6681038109245)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(18169592493/10000000000000:ℚ), (9144092461/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18169592493,18288184922)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18169592493,18288184922)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(81574882258623/10000000000000:ℚ), (81751771892331/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81574882258623,81751771892331)) (right:=powerIntervalFromScaled (2:ℚ) (81574882258623,81751771892331)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(714373821151/1250000000000:ℚ), (1147916959671/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4157288608247/5000000000000:ℚ) (5714990569208,5718287905686)) (right:=powerIntervalFromScaled (1664958148607/2000000000000:ℚ) (5736297187889,5739584798355)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(13339128971937/5000000000000:ℚ), (5336207621849/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(18169592493/5000000000000:ℚ), (9144092461/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(81611221443609/10000000000000:ℚ), (3271533930487/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1964373821151/1250000000000:ℚ), (3147916959671/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1964373821151/2500000000000:ℚ), (3934896199589/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6911272785927/5000000000000:ℚ), (13827639906673/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13339128971937/5000000000000:ℚ) (13822545571854,13827164070642)) (right:=powerIntervalFromScaled (5336207621849/2000000000000:ℚ) (13823020758551,13827639906673)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(2498581257267/1250000000000:ℚ), (20017268247571/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81611221443609/10000000000000:ℚ) (19988650058136,20002941779706)) (right:=powerIntervalFromScaled (3271533930487/400000000000:ℚ) (20002951525732,20017268247571)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9234617411969/10000000000000:ℚ), (2310035293321/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1964373821151/2500000000000:ℚ) (9234617411969,9235375499580)) (right:=powerIntervalFromScaled (3934896199589/5000000000000:ℚ) (9239387613484,9240141173284)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3613894018257/2500000000000:ℚ), (14481607706421/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7184074553753/5000000000000:ℚ), (574940965537/400000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14368149107506,14373524138425)) (right:=powerIntervalFromScaled (3:ℚ) (14368149107506,14373524138425)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16159857301211/10000000000000:ℚ), (16165902598487/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5386619100403/10000000000000:ℚ), (673579274937/1250000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(973886204869/2500000000000:ℚ), (1949219183791/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5518392293579/10000000000000:ℚ), (1386105981743/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(189964706679/2500000000000:ℚ), (765382588031/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-44491903693/500000000000:ℚ), (-889467787541/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2697321661389/10000000000000:ℚ), (-2693419644147/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-3159550451/31250000000:ℚ), (-252372080981/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9812638314641/10000000000000:ℚ), (9813680369383/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨13339128971937, 10000000000000, 1⟩ ⟨5336207621849, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10824736513703/10000000000000:ℚ), (-2164425327713/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-38073155847/10000000000000:ℚ), (-37826264859/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-38073155847/5000000000000:ℚ), (-37826264859/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(5654339964207/1000000000000:ℚ), (28333005096477/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7058406666297/1250000000000:ℚ), (14147589415809/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(42747475372761/2500000000000:ℚ), (34307904333337/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20906388883527/10000000000000:ℚ), (5254777426203/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10496908386063/5000000000000:ℚ), (10507748493431/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨81611221443609, 80000000000000, 3⟩ ⟨3271533930487, 3200000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-21821620667/2000000000000:ℚ), (12646466343/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(80693186489/5000000000000:ℚ), (163996248117/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(31434392459/5000000000000:ℚ), (3196646329/500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34693461819/10000000000000:ℚ), (17723562393/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(3050780816209/5000000000000:ℚ), (1526113795131/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1102519854271/1250000000000:ℚ), (4420116259289/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1071301853523/1000000000000:ℚ), (10850029446389/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9449052507411/10000000000000:ℚ), (191833566279/200000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(948374596923/1000000000000:ℚ), (601695339921/625000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3045265350583/10000000000000:ℚ), (1537031834099/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(30850844331371/10000000000000:ℚ), (15806710303411/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-461437068809/2500000000000:ℚ), (-229183991769/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4157288608247, 2500000000000, -1⟩ ⟨1664958148607, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-529691437107/5000000000000:ℚ), (-523913740629/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1605627168731/5000000000000:ℚ), (-793238147921/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(649/320:ℚ), (65/32:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6873459011087/10000000000000:ℚ), (6894569455883/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4157288608247/5000000000000:ℚ) (6873459011087,6877424740662)) (right:=powerIntervalFromScaled (1664958148607/2000000000000:ℚ) (6890620274976,6894569455883)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20620377033261/10000000000000:ℚ), (20683708367649/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23894962705111/10000000000000:ℚ), (-4758665924989/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1964373821151/1250000000000:ℚ), (3934896199589/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15205203337463/10000000000000:ℚ), (-3779218119437/2500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2411172034187/10000000000000:ℚ), (-1197767048351/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1964373821151, 1250000000000, -1⟩ ⟨3934896199589, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12809669240761/10000000000000:ℚ), (-12705700443561/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(569894120037/2500000000000:ℚ), (2296147764093/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(335041851393/2000000000000:ℚ), (842711391753/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(773495828653/5000000000000:ℚ), (1557354445627/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-249364941739/1250000000000:ℚ), (-1965561258641/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(71164236559/2500000000000:ℚ), (82646626363/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(57738543653/10000000000000:ℚ), (58581050607/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(57738543653/5000000000000:ℚ), (58581050607/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(2429599190237/1000000000000:ℚ), (894621481749/312500000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4157288608247/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14481607706421/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2310035293321/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (30850844331371/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(894621481749/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4157288608247/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14481607706421/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2310035293321/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(30850844331371/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (894621481749/312500000000 : ℝ)≤(30850844331371/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell10 (p : ℝ) (ha : (97/32 : ℝ)≤p) (hb : p≤(971/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(97/32:ℚ), (971/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/971:ℚ), (32/97:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/291:ℚ), (11/2913:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(20618556701/2000000000000:ℚ), (22657054583/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1660876945417/2000000000000:ℚ), (1662915443299/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6675478935409/10000000000000:ℚ), (6678257943877/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6675478935409,6678257943877)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6675478935409,6678257943877)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(2256471137/1250000000000:ℚ), (1135599531/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (18051769096,18169592496)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (18051769096,18169592496)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(10218971486541/1250000000000:ℚ), (81929045099283/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81751771892328,81929045099283)) (right:=powerIntervalFromScaled (2:ℚ) (81751771892328,81929045099283)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5690475752343/10000000000000:ℚ), (5714990569213/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1660876945417/2000000000000:ℚ) (5690475752343,5693780769791)) (right:=powerIntervalFromScaled (1662915443299/2000000000000:ℚ) (5711695134079,5714990569213)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26675478935409/10000000000000:ℚ), (26678257943877/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(2256471137/625000000000:ℚ), (1135599531/312500000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(2044696885763/250000000000:ℚ), (3278615371371/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15690475752343/10000000000000:ℚ), (15714990569213/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7845237876171/10000000000000:ℚ), (7857495284607/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6908731874543/5000000000000:ℚ), (6911272785929/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26675478935409/10000000000000:ℚ) (13817463749086,13822070549736)) (right:=powerIntervalFromScaled (26678257943877/10000000000000:ℚ) (13817938123832,13822545571858)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994318208763/5000000000000:ℚ), (156384569833/78125000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2044696885763/250000000000:ℚ) (19988636417526,20002913376286)) (right:=powerIntervalFromScaled (3278615371371/400000000000:ℚ) (20002923031337,20017224938624)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1153827529683/1250000000000:ℚ), (9236132087773/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7845237876171/10000000000000:ℚ) (9230620237464,9231381332519)) (right:=powerIntervalFromScaled (7857495284607/10000000000000:ℚ) (9235375499578,9236132087773)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14460893844489/10000000000000:ℚ), (1810862805769/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14362787151521/10000000000000:ℚ), (14368149107509/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14362787151521,14368149107509)) (right:=powerIntervalFromScaled (3:ℚ) (14362787151521,14368149107509)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3230765341863/2000000000000:ℚ), (504995540663/312500000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1076921780621/2000000000000:ℚ), (2693309550203/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1947763121891/5000000000000:ℚ), (3898413774209/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(689137194231/1250000000000:ℚ), (5539106155511/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(763867912227/10000000000000:ℚ), (96172470317/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-889467787543/10000000000000:ℚ), (-88909765531/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1349489408913/5000000000000:ℚ), (-1347538633829/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-505891351447/5000000000000:ℚ), (-63138428897/625000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2452899146249/2500000000000:ℚ), (9812638314643/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26675478935409, 20000000000000, 1⟩ ⟨26678257943877, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10824421017537/10000000000000:ℚ), (-2705452861837/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-18913132433/5000000000000:ℚ), (-37580974877/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-18913132433/2500000000000:ℚ), (-37580974877/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(56666010192943/10000000000000:ℚ), (28394443308271/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(56590357663211/10000000000000:ℚ), (14178431166697/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(10721220104163/625000000000:ℚ), (34418141657157/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20928288589689/10000000000000:ℚ), (21041102654877/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10507719587539/5000000000000:ℚ), (10518559611341/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨2044696885763, 2000000000000, 3⟩ ⟨3278615371371, 3200000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-108830632993/10000000000000:ℚ), (25663479799/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(20212733643/1250000000000:ℚ), (82155719667/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(62991387491/10000000000000:ℚ), (16013849459/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34727766429/10000000000000:ℚ), (7096192969/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101586225791/10000000000000:ℚ), (3052236878109/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1764687813883/2000000000000:ℚ), (8843491579143/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2142596162871/2000000000000:ℚ), (1356260562167/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9452533346727/10000000000000:ℚ), (9595263088519/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2371815278289/2500000000000:ℚ), (2407686013341/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(189964028989/625000000000:ℚ), (1534084850101/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(773039143869/250000000000:ℚ), (31686077966377/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-464503593277/2500000000000:ℚ), (-1845748275233/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1660876945417, 1000000000000, -1⟩ ⟨1662915443299, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-530926730989/5000000000000:ℚ), (-525159290257/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-322206159869/1000000000000:ℚ), (-3183778197183/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(65/32:ℚ), (651/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3426187453589/5000000000000:ℚ), (6873459011091/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1660876945417/2000000000000:ℚ) (6852374907178,6856354753436)) (right:=powerIntervalFromScaled (1662915443299/2000000000000:ℚ) (6869495568274,6873459011091)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(10278562360767/5000000000000:ℚ), (20620377033273/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23842438631963/10000000000000:ℚ), (-23740902918717/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7845237876171/5000000000000:ℚ), (7857495284607/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15195484833151/10000000000000:ℚ), (-1510716968881/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-485356770517/2000000000000:ℚ), (-1205586017091/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7845237876171, 5000000000000, -1⟩ ⟨7857495284607, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12784312798969/10000000000000:ℚ), (-507215433449/400000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2291603736681/10000000000000:ℚ), (288517410951/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(337084556701/2000000000000:ℚ), (339123054583/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(155574976541/1000000000000:ℚ), (1566092663069/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-400428369537/2000000000000:ℚ), (-1972750729001/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(72365472249/2500000000000:ℚ), (335388558607/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(58349418733/10000000000000:ℚ), (591945219/100000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(58349418733/5000000000000:ℚ), (591945219/50000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(24450057176321/10000000000000:ℚ), (28739665783279/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1660876945417/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1810862805769/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9236132087773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (773039143869/250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(28739665783279/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1660876945417/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1810862805769/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9236132087773/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(773039143869/250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (28739665783279/10000000000000 : ℝ)≤(773039143869/250000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell11 (p : ℝ) (ha : (971/320 : ℝ)≤p) (hb : p≤(243/80 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(971/320:ℚ), (243/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(80/243:ℚ), (320/971:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(11/2913:ℚ), (1/243:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(56642636457/5000000000000:ℚ), (30864197531/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(2073553302469/2500000000000:ℚ), (4152192363543/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6672701083367/10000000000000:ℚ), (1668869733853/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6672701083367,6675478935412)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6672701083367,6675478935412)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(17934709743/10000000000000:ℚ), (18051769099/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17934709743,18051769099)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17934709743,18051769099)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(1024113063741/125000000000:ℚ), (16421340542247/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81929045099280,82106702711235)) (right:=powerIntervalFromScaled (2:ℚ) (81929045099280,82106702711235)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5666040246917/10000000000000:ℚ), (1422618938087/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2073553302469/2500000000000:ℚ) (5666040246917,5669352785632)) (right:=powerIntervalFromScaled (4152192363543/5000000000000:ℚ) (5687172653333,5690475752348)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26672701083367/10000000000000:ℚ), (6668869733853/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(17934709743/5000000000000:ℚ), (18051769099/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(40982457259383/5000000000000:ℚ), (82142806249433/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15666040246917/10000000000000:ℚ), (3922618938087/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3916510061729/5000000000000:ℚ), (3922618938087/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(138123943931/100000000000:ℚ), (13817463749089/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26672701083367/10000000000000:ℚ) (13812394393100,13816989538630)) (right:=powerIntervalFromScaled (6668869733853/2500000000000:ℚ) (13812867958133,13817463749089)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988623023347/10000000000000:ℚ), (20017181938817/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40982457259383/5000000000000:ℚ) (19988623023347,20002885250145)) (right:=powerIntervalFromScaled (82142806249433/10000000000000:ℚ) (20002894815073,20017181938817)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9226640992241/10000000000000:ℚ), (4616070462047/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3916510061729/5000000000000:ℚ) (9226640992241,9227405069809)) (right:=powerIntervalFromScaled (3922618938087/5000000000000:ℚ) (9231381332517,9232140924094)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14466202615993/10000000000000:ℚ), (7246094112697/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1435743822319/1000000000000:ℚ), (3590696787881/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14357438223190,14362787151524)) (right:=powerIntervalFromScaled (3:ℚ) (14357438223190,14362787151524)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16147810769621/10000000000000:ℚ), (403845667733/250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5382603589873/10000000000000:ℚ), (5384608903107/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895507661619/10000000000000:ℚ), (487298649121/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2753905887303/5000000000000:ℚ), (5533797384007/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(383929537953/5000000000000:ℚ), (773359007759/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-55568603457/625000000000:ℚ), (-444363838551/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2700634128011/10000000000000:ℚ), (-1348366522603/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-506254338391/5000000000000:ℚ), (-1010940816371/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9810555180381/10000000000000:ℚ), (4905798292499/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26672701083367, 20000000000000, 1⟩ ⟨6668869733853, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-541205263089/500000000000:ℚ), (-676343499797/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9395243721/2500000000000:ℚ), (-7467455103/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9395243721/1250000000000:ℚ), (-7467455103/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(5678888661653/1000000000000:ℚ), (56912029489371/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(28356862333381/5000000000000:ℚ), (56837354938341/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(34418141657141/2000000000000:ℚ), (172643465625211/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10475093081379/5000000000000:ℚ), (21063093475891/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10518530954923/5000000000000:ℚ), (21058741791757/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨40982457259383, 40000000000000, 3⟩ ⟨82142806249433, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-108555628999/10000000000000:ℚ), (5206313209/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(162017624901/10000000000000:ℚ), (16462688993/1000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(63114089911/10000000000000:ℚ), (32088984429/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(6952410551/2000000000000:ℚ), (17757393809/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(762701350879/1250000000000:ℚ), (6104492338381/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1765342764369/2000000000000:ℚ), (884674519883/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712940367753/10000000000000:ℚ), (434005473113/400000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(147750091901/156250000000:ℚ), (9598839588821/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9490767934419/10000000000000:ℚ), (9634354376439/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(189599940903/625000000000:ℚ), (122491653949/400000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(30992374185331/10000000000000:ℚ), (31758825749609/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-467567562451/2500000000000:ℚ), (-929007186553/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨2073553302469, 1250000000000, -1⟩ ⟨4152192363543, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-212854550137/2000000000000:ℚ), (-131594802717/1250000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1616364240103/5000000000000:ℚ), (-638892767191/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(651/320:ℚ), (163/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6831317333597/10000000000000:ℚ), (6852374907183/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2073553302469/2500000000000:ℚ) (6831317333597,6835311128584)) (right:=powerIntervalFromScaled (4152192363543/5000000000000:ℚ) (6848397371070,6852374907183)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20493952000791/10000000000000:ℚ), (20557124721549/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-4757970640351/2000000000000:ℚ), (-11844207918373/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3916510061729/2500000000000:ℚ), (3922618938087/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1898202483429/1250000000000:ℚ), (-15097321592177/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2442369455509/10000000000000:ℚ), (-121339192629/500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3916510061729, 2500000000000, -1⟩ ⟨3922618938087, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3189709003713/2500000000000:ℚ), (-3163738034167/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1151788613859/5000000000000:ℚ), (2320077023277/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(847807636457/5000000000000:ℚ), (426446697531/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1564483338413/10000000000000:ℚ), (1574806403289/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2009269665471/10000000000000:ℚ), (-1979846176623/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(294307562247/10000000000000:ℚ), (170115423327/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(11792151209/2000000000000:ℚ), (59808415489/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(11792151209/1000000000000:ℚ), (59808415489/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(12302096613023/5000000000000:ℚ), (14426156882823/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2073553302469/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7246094112697/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4616070462047/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (30992374185331/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(14426156882823/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(2073553302469/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7246094112697/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4616070462047/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(30992374185331/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (14426156882823/5000000000000 : ℝ)≤(30992374185331/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell12 (p : ℝ) (ha : (243/80 : ℝ)≤p) (hb : p≤(973/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(243/80:ℚ), (973/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/973:ℚ), (80/243:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/243:ℚ), (13/2919:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(123456790123/10000000000000:ℚ), (26721479959/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1656812520041/2000000000000:ℚ), (8294213209877/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6669924387267/10000000000000:ℚ), (667270108337/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6669924387267,6672701083370)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6669924387267,6672701083370)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(8909204739/5000000000000:ℚ), (8967354873/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17818409478,17934709746)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17818409478,17934709746)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(1282917229863/156250000000:ℚ), (16456949112349/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82106702711232,82284745561745)) (right:=powerIntervalFromScaled (2:ℚ) (82106702711232,82284745561745)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5641683951197/10000000000000:ℚ), (2833020123461/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1656812520041/2000000000000:ℚ) (5641683951197,5645003852598)) (right:=powerIntervalFromScaled (8294213209877/10000000000000:ℚ) (5662729643686,5666040246922)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26669924387267/10000000000000:ℚ), (2667270108337/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(8909204739/2500000000000:ℚ), (8967354873/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(20535584882547/2500000000000:ℚ), (82320614981237/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15641683951197/10000000000000:ℚ), (7833020123461/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3910420987799/5000000000000:ℚ), (7833020123461/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(431479295589/312500000000:ℚ), (13812394393103/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26669924387267/10000000000000:ℚ) (13807337458848,13811920992071)) (right:=powerIntervalFromScaled (2667270108337/1000000000000:ℚ) (13807810216396,13812394393103)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4997152468239/2500000000000:ℚ), (10008569622651/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20535584882547/2500000000000:ℚ) (19988609872956,20002857398541)) (right:=powerIntervalFromScaled (82320614981237/10000000000000:ℚ) (20002866874189,20017139245302)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1844535926741/2000000000000:ℚ), (1845633527979/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3910420987799/5000000000000:ℚ) (9222679633705,9223446668995)) (right:=powerIntervalFromScaled (7833020123461/10000000000000:ℚ) (9227405069807,9228167639895)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14471502408689/10000000000000:ℚ), (3624366266299/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(717605113773/500000000000:ℚ), (14357438223193/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14352102275460,14357438223193)) (right:=powerIntervalFromScaled (3:ℚ) (14352102275460,14357438223193)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16141809429209/10000000000000:ℚ), (8073905384813/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5380603143069/10000000000000:ℚ), (1345650897469/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(973872268257/2500000000000:ℚ), (243647788989/625000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1375633733701/2500000000000:ℚ), (5528497591311/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(154366472021/2000000000000:ℚ), (155464073259/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-55545479819/625000000000:ℚ), (-888357852851/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-540457518639/2000000000000:ℚ), (-1349193489017/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1013234066193/10000000000000:ℚ), (-1011666186187/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9809514100727/10000000000000:ℚ), (9810555180383/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26669924387267, 20000000000000, 1⟩ ⟨2667270108337, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-676486827911/625000000000:ℚ), (-5410590143457/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-18668637761/5000000000000:ℚ), (-37095156457/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-18668637761/2500000000000:ℚ), (-37095156457/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(711400368617/125000000000:ℚ), (57035439389221/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(14209338734579/2500000000000:ℚ), (56961249076307/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(86321732812567/5000000000000:ℚ), (86598898986323/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(20972081618253/10000000000000:ℚ), (5271270545837/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4211736994713/2000000000000:ℚ), (10540182345607/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨20535584882547, 20000000000000, 3⟩ ⟨82320614981237, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-108283072961/10000000000000:ℚ), (26397209783/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(32466728021/2000000000000:ℚ), (20617824971/1250000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(63236892121/10000000000000:ℚ), (6430063959/1000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17398160403/5000000000000:ℚ), (3554859311/1000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(381352211011/625000000000:ℚ), (1526127731743/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8829983104327/10000000000000:ℚ), (8849993390389/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712897213953/10000000000000:ℚ), (10850186456359/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9459470139759/10000000000000:ℚ), (9602407842327/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1898853292113/2000000000000:ℚ), (9637956435437/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3027789070873/10000000000000:ℚ), (1528214280857/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3882908707361/1250000000000:ℚ), (15915831997931/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1882515927287/10000000000000:ℚ), (-935135124901/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1656812520041, 1000000000000, -1⟩ ⟨8294213209877, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-266660275237/2500000000000:ℚ), (-105514736527/1000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3243255597571/10000000000000:ℚ), (-3205010122007/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(163/80:ℚ), (653/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6810286478349/10000000000000:ℚ), (3415658666801/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1656812520041/2000000000000:ℚ) (6810286478349,6814294054777)) (right:=powerIntervalFromScaled (8294213209877/10000000000000:ℚ) (6827325872143,6831317333602)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20430859435047/10000000000000:ℚ), (10246976000403/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23737207598377/10000000000000:ℚ), (-11817934778527/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3910420987799/2500000000000:ℚ), (7833020123461/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15175608759543/10000000000000:ℚ), (-3771832126133/2500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-245792874719/1000000000000:ℚ), (-152648090969/625000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3910420987799, 2500000000000, -1⟩ ⟨7833020123461, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12733239304039/10000000000000:ℚ), (-6314699878671/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(463099416063/2000000000000:ℚ), (466392219777/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1705786790123/10000000000000:ℚ), (343187479959/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1573192508871/10000000000000:ℚ), (197936974811/1250000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2016303093909/10000000000000:ℚ), (-993423854489/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(149596993203/5000000000000:ℚ), (345113389907/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(5957251921/1000000000000:ℚ), (30211347593/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(5957251921/500000000000:ℚ), (30211347593/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(4951682236037/2000000000000:ℚ), (28965821362233/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1656812520041/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3624366266299/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1845633527979/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3882908707361/1250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(28965821362233/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1656812520041/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3624366266299/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1845633527979/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(3882908707361/1250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (28965821362233/10000000000000 : ℝ)≤(3882908707361/1250000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell13 (p : ℝ) (ha : (973/320 : ℝ)≤p) (hb : p≤(487/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(973/320:ℚ), (487/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/487:ℚ), (320/973:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(13/2919:ℚ), (7/1461:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(66803699897/5000000000000:ℚ), (5749486653/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(330957313347/400000000000:ℚ), (4142031300103/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6667148846627/10000000000000:ℚ), (666992438727/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6667148846627,6669924387270)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6667148846627,6669924387270)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(885143169/500000000000:ℚ), (17818409481/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17702863380,17818409481)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17702863380,17818409481)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(41142372780871/5000000000000:ℚ), (41231587243087/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82284745561742,82463174486174)) (right:=powerIntervalFromScaled (2:ℚ) (82284745561742,82463174486174)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(702175845319/1250000000000:ℚ), (2820841975601/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (330957313347/400000000000:ℚ) (5617406762552,5620733869177)) (right:=powerIntervalFromScaled (4142031300103/5000000000000:ℚ) (5638366002280,5641683951202)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26667148846627/10000000000000:ℚ), (2666992438727/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(885143169/250000000000:ℚ), (17818409481/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(41160075644251/5000000000000:ℚ), (5156175706571/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1952175845319/1250000000000:ℚ), (7820841975601/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1952175845319/2500000000000:ℚ), (7820841975601/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13802292901497/10000000000000:ℚ), (3451834364713/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26667148846627/10000000000000:ℚ) (13802292901497,13806864865017)) (right:=powerIntervalFromScaled (2666992438727/1000000000000:ℚ) (13802764853781,13807337458852)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988596963739/10000000000000:ℚ), (10008548427627/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41160075644251/5000000000000:ℚ) (19988596963739,20002829818760)) (right:=powerIntervalFromScaled (5156175706571/625000000000:ℚ) (20002839205964,20017096855254)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(2304684029823/2500000000000:ℚ), (9224212192859/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1952175845319/2500000000000:ℚ) (9218736119292,9219506087655)) (right:=powerIntervalFromScaled (7820841975601/10000000000000:ℚ) (9223446668993,9224212192859)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1447679324367/1000000000000:ℚ), (14502732986549/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7173389630753/5000000000000:ℚ), (14352102275463/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14346779261506,14352102275463)) (right:=powerIntervalFromScaled (3:ℚ) (14346779261506,14352102275463)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3227164527083/2000000000000:ℚ), (8070904714607/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2689303772569/5000000000000:ℚ), (168143848221/312500000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1947735239023/5000000000000:ℚ), (243646254171/625000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5497267013451/10000000000000:ℚ), (552320675633/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(775787807141/10000000000000:ℚ), (195315970177/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-888357852853/10000000000000:ℚ), (-177597636499/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1351969607311/5000000000000:ℚ), (-1350019533699/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-506979435667/5000000000000:ℚ), (-506195486007/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9808473345967/10000000000000:ℚ), (9809514100729/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26667148846627, 20000000000000, 1⟩ ⟨2666992438727, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10823472972063/10000000000000:ℚ), (-10820864317981/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-2318447279/625000000000:ℚ), (-36854607457/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-2318447279/312500000000:ℚ), (-36854607457/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(5703543938921/1000000000000:ℚ), (57159116895119/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(28480624538141/5000000000000:ℚ), (11417081536041/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(173197797972569/10000000000000:ℚ), (678725428229/39062500000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10496987485793/5000000000000:ℚ), (2638383599079/1250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10540154181699/5000000000000:ℚ), (10550993959101/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨41160075644251, 40000000000000, 3⟩ ⟨5156175706571, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-13501618327/1250000000000:ℚ), (13380214617/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(81324957309/5000000000000:ℚ), (165258568701/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(12671958813/2000000000000:ℚ), (32211704987/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34830570589/10000000000000:ℚ), (8895595331/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(381353745829/625000000000:ℚ), (3052264760977/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1104155866213/1250000000000:ℚ), (8853236166541/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2142570274273/2000000000000:ℚ), (10850233401297/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(295716442139/312500000000:ℚ), (4802983938189/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9497756719037/10000000000000:ℚ), (4820775128851/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(3021994461717/10000000000000:ℚ), (3050581287317/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3113425221129/1000000000000:ℚ), (7976148186109/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1894751427453/10000000000000:ℚ), (-376503185457/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨330957313347, 200000000000, -1⟩ ⟨4142031300103, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-534479435989/5000000000000:ℚ), (-528742885027/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-406705445823/1250000000000:ℚ), (-321541766957/1000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(653/320:ℚ), (327/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6789282528001/10000000000000:ℚ), (3405143239177/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (330957313347/400000000000:ℚ) (6789282528001,6793303719243)) (right:=powerIntervalFromScaled (4142031300103/5000000000000:ℚ) (6806281258835,6810286478354)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20367847584003/10000000000000:ℚ), (10215429717531/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11842251500823/5000000000000:ℚ), (-23583265253573/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1952175845319/1250000000000:ℚ), (7820841975601/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-947840739573/625000000000:ℚ), (-7538595373473/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1236730816243/5000000000000:ℚ), (-491585749437/2000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1952175845319, 1250000000000, -1⟩ ⟨7820841975601, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12707523085983/10000000000000:ℚ), (-630186455723/500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2327363421423/10000000000000:ℚ), (585947910531/2500000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(857968699897/5000000000000:ℚ), (69042686653/400000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(98867338037/625000000000:ℚ), (1592160980131/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1011621120581/5000000000000:ℚ), (-1993755435017/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(304121180261/10000000000000:ℚ), (350036207107/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(6018467217/1000000000000:ℚ), (6103732513/1000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(6018467217/500000000000:ℚ), (6103732513/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(24912721815157/10000000000000:ℚ), (29080178929801/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (330957313347/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14502732986549/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9224212192859/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3113425221129/1000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29080178929801/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(330957313347/400000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14502732986549/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9224212192859/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(3113425221129/1000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29080178929801/10000000000000 : ℝ)≤(3113425221129/1000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell14 (p : ℝ) (ha : (487/160 : ℝ)≤p) (hb : p≤(195/64 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(487/160:ℚ), (195/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(64/195:ℚ), (160/487:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(7/1461:ℚ), (1/195:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(35934291581/2500000000000:ℚ), (153846153847/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8263823846153/10000000000000:ℚ), (2068483208419/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(3332187230483/5000000000000:ℚ), (666714884663/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6664374460966,6667148846630)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6664374460966,6667148846630)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(17588066557/10000000000000:ℚ), (17702863383/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17588066557,17702863383)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17588066557,17702863383)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(82463174486171/10000000000000:ℚ), (826419903217/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82463174486171,82641990321700)) (right:=powerIntervalFromScaled (2:ℚ) (82463174486171,82641990321700)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2796604288731/5000000000000:ℚ), (5617406762557/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8263823846153/10000000000000:ℚ) (5593208577462,5596542732966)) (right:=powerIntervalFromScaled (2068483208419/2500000000000:ℚ) (5614081625361,5617406762557)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(13332187230483/5000000000000:ℚ), (2666714884663/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(17588066557/5000000000000:ℚ), (17702863383/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(16499670123857/2000000000000:ℚ), (41338698024233/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7796604288731/5000000000000:ℚ), (15617406762557/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7796604288731/10000000000000:ℚ), (7808703381279/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3449315169107/2500000000000:ℚ), (13802292901501/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13332187230483/5000000000000:ℚ) (13797260676428,13801821112646)) (right:=powerIntervalFromScaled (2666714884663/1000000000000:ℚ) (13797731825658,13802292901501)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988584293107/10000000000000:ℚ), (500426369147/250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16499670123857/2000000000000:ℚ) (19988584293107,20002802508114)) (right:=powerIntervalFromScaled (41338698024233/5000000000000:ℚ) (20002811807703,20017054765880)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9214810406477/10000000000000:ℚ), (1844054908141/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7796604288731/10000000000000:ℚ) (9214810406477,9215583283400)) (right:=powerIntervalFromScaled (7808703381279/10000000000000:ℚ) (9219506087653,9220274540705)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14482075141973/10000000000000:ℚ), (906749500649/625000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14341469134723/10000000000000:ℚ), (14346779261509/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14341469134723,14346779261509)) (right:=powerIntervalFromScaled (3:ℚ) (14341469134723,14346779261509)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8064925167911/5000000000000:ℚ), (806791131771/500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5376616778607/10000000000000:ℚ), (268930377257/500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895451876711/10000000000000:ℚ), (3898315521667/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(343250499351/625000000000:ℚ), (5517924858027/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(155945091859/2000000000000:ℚ), (785189593523/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-887988182497/10000000000000:ℚ), (-887618665969/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1352794496773/5000000000000:ℚ), (-2701689314543/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1014683092419/10000000000000:ℚ), (-1013115174059/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9807432916033/10000000000000:ℚ), (9808473345969/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨13332187230483, 10000000000000, 1⟩ ⟨2666714884663, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2705789109597/2500000000000:ℚ), (-2705137022523/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-4606825933/1250000000000:ℚ), (-36615618331/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-4606825933/625000000000:ℚ), (-36615618331/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(14289779223777/2500000000000:ℚ), (28641531293677/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(2854270384009/500000000000:ℚ), (14302457837673/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(173753709626547/10000000000000:ℚ), (272361257651/15625000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21015866238057/10000000000000:ℚ), (1320565832439/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5275483019133/2500000000000:ℚ), (2640451433737/1250000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨16499670123857, 16000000000000, 3⟩ ⟨41338698024233, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-107745231839/10000000000000:ℚ), (6780310623/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(162966448293/10000000000000:ℚ), (16557479659/1000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(15870698921/2500000000000:ℚ), (12909255991/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(34864802109/10000000000000:ℚ), (17808076133/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101684478333/10000000000000:ℚ), (6104548123289/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4418252655391/5000000000000:ℚ), (8856473539969/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712802858253/10000000000000:ℚ), (135628471011/125000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9466373935031/10000000000000:ℚ), (9609519718203/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(475061936857/500000000000:ℚ), (9645135870469/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(15081075879/50000000000:ℚ), (761187368471/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(31205321878321/10000000000000:ℚ), (31977612034629/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1906976772131/10000000000000:ℚ), (-37895028549/200000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8263823846153, 5000000000000, -1⟩ ⟨2068483208419, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1071226421581/10000000000000:ℚ), (-1059773993617/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-652778600651/2000000000000:ℚ), (-3225687093071/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(327/160:ℚ), (131/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(42301910423/62500000000:ℚ), (3394641264003/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8263823846153/10000000000000:ℚ) (6768305667680,6772340307775)) (right:=powerIntervalFromScaled (2068483208419/2500000000000:ℚ) (6785263717046,6789282528006)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(126905731269/62500000000:ℚ), (10183923792009/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23631740587273/10000000000000:ℚ), (-23530604096111/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7796604288731/5000000000000:ℚ), (7808703381279/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7577574708207/5000000000000:ℚ), (-15066908644861/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-622242004221/2500000000000:ℚ), (-2473461632481/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7796604288731, 5000000000000, -1⟩ ⟨7808703381279, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12681687783933/10000000000000:ℚ), (-12577940627977/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(467835275577/2000000000000:ℚ), (2355568780569/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(431516791581/2500000000000:ℚ), (1736176153847/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(397634542163/2500000000000:ℚ), (32016041579/200000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-126880451057/625000000000:ℚ), (-2000569465183/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(309089160973/10000000000000:ℚ), (177499657693/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(60797179187/10000000000000:ℚ), (30826134889/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(60797179187/5000000000000:ℚ), (30826134889/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(25067135572297/10000000000000:ℚ), (29195377164959/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8263823846153/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(906749500649/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1844054908141/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (31205321878321/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29195377164959/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8263823846153/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (906749500649/625000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1844054908141/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(31205321878321/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29195377164959/10000000000000 : ℝ)≤(31205321878321/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell15 (p : ℝ) (ha : (195/64 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(195/64:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(20/61:ℚ), (64/195:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/195:ℚ), (1/183:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(76923076923/5000000000000:ℚ), (16393442623/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(825373557377/1000000000000:ℚ), (4131911923077/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1665400307451/2500000000000:ℚ), (6664374460969/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6661601229804,6664374460969)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6661601229804,6664374460969)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(17474014151/10000000000000:ℚ), (13740677/7812500000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17474014151,17588066560)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17474014151,17588066560)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(82641990321697/10000000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82641990321697,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82641990321697,82821193907312)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5569089291531/10000000000000:ℚ), (5593208577467/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (825373557377/1000000000000:ℚ) (5569089291531,5572430340678)) (right:=powerIntervalFromScaled (4131911923077/5000000000000:ℚ) (5589876408296,5593208577467)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6665400307451/2500000000000:ℚ), (26664374460969/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(17474014151/5000000000000:ℚ), (13740677/3906250000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(82676938349999/10000000000000:ℚ), (5178523127527/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15569089291531/10000000000000:ℚ), (15593208577467/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1556908929153/2000000000000:ℚ), (3898302144367/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13792240739233/10000000000000:ℚ), (13797260676431/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6665400307451/2500000000000:ℚ) (13792240739233,13796789690345)) (right:=powerIntervalFromScaled (26664374460969/10000000000000:ℚ) (13792711087613,13797260676431)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(39977143717/20000000000:ℚ), (5004253243603/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82676938349999/10000000000000:ℚ) (19988571858500,20002775463943)) (right:=powerIntervalFromScaled (5178523127527/625000000000:ℚ) (20002784676736,20017012974412)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(287840701649/312500000000:ℚ), (9216354641181/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1556908929153/2000000000000:ℚ) (9210902452768,9211678213876)) (right:=powerIntervalFromScaled (3898302144367/5000000000000:ℚ) (9215583283398,9216354641181)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14487348124577/10000000000000:ℚ), (725662107879/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14336171848731/10000000000000:ℚ), (7170734567363/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14341469134726)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14341469134726)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16123892478267/10000000000000:ℚ), (16129850335827/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5374630826089/10000000000000:ℚ), (5376616778609/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895433269061/10000000000000:ℚ), (3898290988581/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(274337892121/500000000000:ℚ), (5512651875423/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(783645358819/10000000000000:ℚ), (24659298351/312500000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-887618665971/10000000000000:ℚ), (-887249303209/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-676809232803/2500000000000:ℚ), (-1351668860357/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-203081345931/2000000000000:ℚ), (-253459698133/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4903196405429/5000000000000:ℚ), (1961486583207/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6665400307451, 5000000000000, 1⟩ ⟨26664374460969, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1082283964569/1000000000000:ℚ), (-1082023160339/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-18307809169/5000000000000:ℚ), (-7275635793/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-18307809169/2500000000000:ℚ), (-7275635793/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(28641531293671/5000000000000:ℚ), (57407277047467/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(28604915675333/5000000000000:ℚ), (57334520689537/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(2178890061207/125000000000:ℚ), (10929393006443/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4207551086573/2000000000000:ℚ), (21151035777693/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21123556110177/10000000000000:ℚ), (10572617671747/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨82676938349999, 80000000000000, 3⟩ ⟨5178523127527, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-107479910629/10000000000000:ℚ), (6869916879/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(163283240991/10000000000000:ℚ), (41472820823/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(63605896923/10000000000000:ℚ), (2586769979/400000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(2181188461/625000000000:ℚ), (35649905941/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101709011419/10000000000000:ℚ), (6104566730939/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8839758260329/10000000000000:ℚ), (8859705523323/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712751692761/10000000000000:ℚ), (5425159656603/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9469813526693/10000000000000:ℚ), (9613063394903/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9504712542069/10000000000000:ℚ), (2412178325211/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(602090232427/2000000000000:ℚ), (3038933069961/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3127647869583/1000000000000:ℚ), (16025360952877/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-479797995771/2500000000000:ℚ), (-1906976772129/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨825373557377, 500000000000, -1⟩ ⟨4131911923077, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-13418051327/125000000000:ℚ), (-531006196043/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-818501130947/2500000000000:ℚ), (-3235819007137/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(131/64:ℚ), (41/20:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3373678040541/5000000000000:ℚ), (1692076416921/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (825373557377/1000000000000:ℚ) (6747356081082,6751404004735)) (right:=powerIntervalFromScaled (4131911923077/5000000000000:ℚ) (6764273431237,6768305667684)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(10121034121623/5000000000000:ℚ), (5076229250763/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-589473038171/250000000000:ℚ), (-23477887250383/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1556908929153/1000000000000:ℚ), (3898302144367/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15144701841789/10000000000000:ℚ), (-1505648252811/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-5008895613/20000000000:ℚ), (-2488968016879/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1556908929153, 1000000000000, -1⟩ ⟨3898302144367, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1265573382491/1000000000000:ℚ), (-1255203472161/1000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2350936076457/10000000000000:ℚ), (73977895053/312500000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(868088076923/5000000000000:ℚ), (174626442623/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1599174919389/10000000000000:ℚ), (804709612471/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-509209533089/2500000000000:ℚ), (-2007289911409/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(314097944101/10000000000000:ℚ), (360002730287/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(61410004839/10000000000000:ℚ), (12453498781/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(61410004839/5000000000000:ℚ), (12453498781/1000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(12610831286233/5000000000000:ℚ), (29311407093261/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (825373557377/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(725662107879/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9216354641181/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3127647869583/1000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29311407093261/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(825373557377/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (725662107879/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9216354641181/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(3127647869583/1000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29311407093261/10000000000000 : ℝ)≤(3127647869583/1000000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower300RateCell16 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(977/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(61/20:ℚ), (977/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/977:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/183:ℚ), (17/2931:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(163934426229/10000000000000:ℚ), (174002047083/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8243667952917/10000000000000:ℚ), (8253735573771/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6658829152661/10000000000000:ℚ), (6661601229807/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6658829152661,6661601229807)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6658829152661,6661601229807)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(8680350667/5000000000000:ℚ), (8737007077/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17360701334,17474014154)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17360701334,17474014154)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(82821193907309/10000000000000:ℚ), (4150039304191/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,83000786083820)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,83000786083820)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5545048799489/10000000000000:ℚ), (5569089291537/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8243667952917/10000000000000:ℚ) (5545048799489,5548396588148)) (right:=powerIntervalFromScaled (8253735573771/10000000000000:ℚ) (5565750245575,5569089291537)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26658829152661/10000000000000:ℚ), (26661601229807/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(8680350667/2500000000000:ℚ), (8737007077/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(82855915309977/10000000000000:ℚ), (648716672751/78125000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15545048799489/10000000000000:ℚ), (15569089291537/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(60722846873/78125000000:ℚ), (7784544645769/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6893616522859/5000000000000:ℚ), (3448060184809/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26658829152661/10000000000000:ℚ) (13787233045718,13791770553718)) (right:=powerIntervalFromScaled (26661601229807/10000000000000:ℚ) (13787702595441,13792240739236)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(999427982869/500000000000:ℚ), (20016971478111/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82855915309977/10000000000000:ℚ) (19988559657380,20002748683614)) (right:=powerIntervalFromScaled (648716672751/78125000000:ℚ) (20002757810425,20016971478111)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9207012215707/10000000000000:ℚ), (9212452452071/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60722846873/78125000000:ℚ) (9207012215707,9207790836764)) (right:=powerIntervalFromScaled (7784544645769/10000000000000:ℚ) (9211678213875,9212452452071)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14492612212399/10000000000000:ℚ), (14518483448953/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1433088735737/1000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14330887357370,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14330887357370,14336171848734)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8058974505417/5000000000000:ℚ), (251935819973/156250000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2686324835139/5000000000000:ℚ), (5374630826091/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(779082931027/2000000000000:ℚ), (3898266467441/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5481516551047/10000000000000:ℚ), (5507387787601/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(787547547929/10000000000000:ℚ), (792987784293/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-887249303211/10000000000000:ℚ), (-886880094151/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2708883028867/10000000000000:ℚ), (-67624607179/250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1016129783253/10000000000000:ℚ), (-507280913821/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4902676515187/5000000000000:ℚ), (490319640543/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26658829152661, 20000000000000, 1⟩ ⟨26661601229807, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10822522594113/10000000000000:ℚ), (-338122339313/312500000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9094544743/2500000000000:ℚ), (-9035569827/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9094544743/1250000000000:ℚ), (-9035569827/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(1793977407733/312500000000:ℚ), (7191470107283/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7166815086189/1250000000000:ℚ), (448902158591/78125000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(174870288103011/10000000000000:ℚ), (175430963577363/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21059642571097/10000000000000:ℚ), (21173016183703/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21145180461569/10000000000000:ℚ), (21166859536219/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨82855915309977, 80000000000000, 3⟩ ⟨648716672751, 625000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-53608482561/5000000000000:ℚ), (13917861067/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(20450036571/1250000000000:ℚ), (83104014333/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2549163909/400000000000:ℚ), (64792318477/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(8733302599/2500000000000:ℚ), (2230227647/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101733532559/10000000000000:ℚ), (1220917068973/2000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2210751447769/2500000000000:ℚ), (1772586425843/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5356348946447/5000000000000:ℚ), (10850358316247/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(947324495049/1000000000000:ℚ), (9616598933457/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4754089080443/5000000000000:ℚ), (9652282575809/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(150235118497/500000000000:ℚ), (1516566012151/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15673861349761/5000000000000:ℚ), (32123922397019/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-193139708201/1000000000000:ℚ), (-959595991541/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8243667952917, 5000000000000, -1⟩ ⟨8253735573771, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1075612280713/10000000000000:ℚ), (-1064201320177/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-410497343069/1250000000000:ℚ), (-3245814026539/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(41/20:ℚ), (657/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6726433950469/10000000000000:ℚ), (3373678040543/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8243667952917/10000000000000:ℚ) (6726433950469,6730494993051)) (right:=powerIntervalFromScaled (8253735573771/10000000000000:ℚ) (6743310584437,6747356081086)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20179301851407/10000000000000:ℚ), (10121034121629/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-2352604698781/1000000000000:ℚ), (-11712557938973/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(60722846873/39062500000:ℚ), (7784544645769/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15134109446209/10000000000000:ℚ), (-752295636543/500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2519900908081/10000000000000:ℚ), (-1252223903247/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨60722846873, 39062500000, -1⟩ ⟨7784544645769, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2525932327943/2000000000000:ℚ), (-12526011822779/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2362642643787/10000000000000:ℚ), (2378963352879/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1746264426229/10000000000000:ℚ), (1756332047083/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(803893895207/5000000000000:ℚ), (1618012547381/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-31929610941/156250000000:ℚ), (-503479221781/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(319147543563/10000000000000:ℚ), (73009293151/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(7752889253/1250000000000:ℚ), (15720740651/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(7752889253/625000000000:ℚ), (15720740651/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(6344078156209/2500000000000:ℚ), (7357065013169/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8243667952917/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14518483448953/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9212452452071/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15673861349761/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(7357065013169/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8243667952917/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14518483448953/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9212452452071/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15673861349761/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (7357065013169/2500000000000 : ℝ)≤(15673861349761/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell17 (p : ℝ) (ha : (977/320 : ℝ)≤p) (hb : p≤(489/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(977/320:ℚ), (489/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/489:ℚ), (320/977:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(17/2931:ℚ), (1/163:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(87001023541/5000000000000:ℚ), (36809815951/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1646724184049/2000000000000:ℚ), (4121833976459/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(104000909829/156250000000:ℚ), (832353644083/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6656058229056,6658829152664)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6656058229056,6658829152664)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(17248123311/10000000000000:ℚ), (17360701337/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17248123311,17360701337)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17248123311,17360701337)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(83000786083817/10000000000000:ℚ), (41590383846929/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83000786083817,83180767693858)) (right:=powerIntervalFromScaled (2:ℚ) (83000786083817,83180767693858)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5521086995199/10000000000000:ℚ), (2772524399747/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1646724184049/2000000000000:ℚ) (5521086995199,5524441370344)) (right:=powerIntervalFromScaled (4121833976459/5000000000000:ℚ) (5541703030822,5545048799494)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(416500909829/156250000000:ℚ), (3332353644083/1250000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(17248123311/5000000000000:ℚ), (17360701337/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(83035282330439/10000000000000:ℚ), (20803872274133/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15521086995199/10000000000000:ℚ), (7772524399747/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7760543497599/10000000000000:ℚ), (7772524399747/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6891118775949/5000000000000:ℚ), (6893616522861/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416500909829/156250000000:ℚ) (13782237551898,13786763658577)) (right:=powerIntervalFromScaled (3332353644083/1250000000000:ℚ) (13782706305149,13787233045722)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(499713692181/250000000000:ℚ), (20016930274263/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83035282330439/10000000000000:ℚ) (19988547687240,20002722164520)) (right:=powerIntervalFromScaled (20803872274133/2500000000000:ℚ) (20002731206153,20016930274263)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(920313965287/1000000000000:ℚ), (9208567931191/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7760543497599/10000000000000:ℚ) (9203139652870,9203921109774)) (right:=powerIntervalFromScaled (7772524399747/10000000000000:ℚ) (9207790836762,9208567931191)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14497867426301/10000000000000:ℚ), (2904743181053/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7162807807349/5000000000000:ℚ), (14330887357373/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14325615614698,14330887357373)) (right:=powerIntervalFromScaled (3:ℚ) (14325615614698,14330887357373)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(322240397637/200000000000:ℚ), (8058974505419/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(107413465879/200000000000:ℚ), (134316241757/250000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895396034969/10000000000000:ℚ), (3898241958209/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1095256818947/2000000000000:ℚ), (5502132573699/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(791432068809/10000000000000:ℚ), (79686034713/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-886880094153/10000000000000:ℚ), (-221627759683/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-677631821939/2500000000000:ℚ), (-338328626891/1250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-508426126711/5000000000000:ℚ), (-1015284279601/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9804313574513/10000000000000:ℚ), (1225669128797/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨416500909829, 312500000000, 1⟩ ⟨3332353644083, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5411102641899/5000000000000:ℚ), (-5409798927057/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9035569829/2500000000000:ℚ), (-35907909379/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9035569829/1250000000000:ℚ), (-35907909379/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(57531760858253/10000000000000:ℚ), (11531302920763/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(57459476299621/10000000000000:ℚ), (57584698785057/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(548221761179/31250000000:ℚ), (175993235661831/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(2635190958467/1250000000000:ℚ), (21194994552011/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10583402563983/5000000000000:ℚ), (21188484045319/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨83035282330439, 80000000000000, 3⟩ ⟨20803872274133, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-106956377583/10000000000000:ℚ), (5637884809/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(163917602883/10000000000000:ℚ), (20815629071/1250000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(63852398033/10000000000000:ℚ), (12983097381/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(1398695487/400000000000:ℚ), (1116167547/312500000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101758041791/10000000000000:ℚ), (6104603965031/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(353849916629/400000000000:ℚ), (8866153370227/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712641476531/10000000000000:ℚ), (10850394707843/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9476668233367/10000000000000:ℚ), (2405031590181/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4755817810271/5000000000000:ℚ), (2413960930557/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(187435546789/625000000000:ℚ), (94604571433/312500000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(981845435161/312500000000:ℚ), (6439442709537/2000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1943592090539/10000000000000:ℚ), (-241424635251/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1646724184049, 1000000000000, -1⟩ ⟨4121833976459, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-215546259767/2000000000000:ℚ), (-1066341131203/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-658763256413/2000000000000:ℚ), (-813918191551/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(657/320:ℚ), (329/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6705539456673/10000000000000:ℚ), (6726433950473/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1646724184049/2000000000000:ℚ) (6705539456673,6709613454221)) (right:=powerIntervalFromScaled (4121833976459/5000000000000:ℚ) (6722375358241,6726433950473)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20116618370019/10000000000000:ℚ), (20179301851419/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5868279533371/2500000000000:ℚ), (-23372291136223/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7760543497599/5000000000000:ℚ), (7772524399747/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3780843142743/2500000000000:ℚ), (-15035199591643/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-633831807253/2500000000000:ℚ), (-629975227019/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7760543497599, 5000000000000, -1⟩ ⟨7772524399747, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-787716978931/625000000000:ℚ), (-12499872362631/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2374296206427/10000000000000:ℚ), (239058104139/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(878166023541/5000000000000:ℚ), (353275815951/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(161637691061/1000000000000:ℚ), (50830692963/312500000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2050058234767/10000000000000:ℚ), (-505112626813/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(16211898583/500000000000:ℚ), (185065267069/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(62636471953/10000000000000:ℚ), (63498641283/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(62636471953/5000000000000:ℚ), (63498641283/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(12765547620733/5000000000000:ℚ), (29545927683773/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1646724184049/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2904743181053/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9208567931191/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (981845435161/312500000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29545927683773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1646724184049/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2904743181053/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9208567931191/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(981845435161/312500000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29545927683773/10000000000000 : ℝ)≤(981845435161/312500000000 : ℝ)).trans h114Lo))
theorem lower300RateCell18 (p : ℝ) (ha : (489/160 : ℝ)≤p) (hb : p≤(979/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(489/160:ℚ), (979/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/979:ℚ), (160/489:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/163:ℚ), (19/2937:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(92024539877/5000000000000:ℚ), (38815117467/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1644718882533/2000000000000:ℚ), (4116810460123/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6653288458509/10000000000000:ℚ), (6656058229059/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6653288458509,6656058229059)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6653288458509,6656058229059)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(17136275317/10000000000000:ℚ), (8624061657/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17136275317,17248123314)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17136275317,17248123314)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(16636153538771/2000000000000:ℚ), (41680569790943/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83180767693855,83361139581886)) (right:=powerIntervalFromScaled (2:ℚ) (83180767693855,83361139581886)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(687150471459/1250000000000:ℚ), (1380271748801/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1644718882533/2000000000000:ℚ) (5497203771672,5500564581372)) (right:=powerIntervalFromScaled (4116810460123/5000000000000:ℚ) (5517734656796,5521086995204)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26653288458509/10000000000000:ℚ), (26656058229059/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(17136275317/5000000000000:ℚ), (8624061657/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(83215040244489/10000000000000:ℚ), (41697817914257/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1937150471459/1250000000000:ℚ), (3880271748801/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1937150471459/2500000000000:ℚ), (3880271748801/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3444313553499/2500000000000:ℚ), (13782237551901/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26653288458509/10000000000000:ℚ) (13777254213996,13781768960947)) (right:=powerIntervalFromScaled (26656058229059/10000000000000:ℚ) (13777722172951,13782237551901)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3997707189119/2000000000000:ℚ), (20016889360183/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83215040244489/10000000000000:ℚ) (19988535945595,20002695904080)) (right:=powerIntervalFromScaled (41697817914257/5000000000000:ℚ) (20002704861332,20016889360183)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1839856944373/2000000000000:ℚ), (2301175259097/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1937150471459/2500000000000:ℚ) (9199284721865,9200068990651)) (right:=powerIntervalFromScaled (3880271748801/5000000000000:ℚ) (9203921109772,9204701036388)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14503113787091/10000000000000:ℚ), (14528939547221/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(895022285937/625000000000:ℚ), (14325615614701/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14320356574992,14325615614701)) (right:=powerIntervalFromScaled (3:ℚ) (14320356574992,14325615614701)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16106105039893/10000000000000:ℚ), (3222403976371/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1342175419991/2500000000000:ℚ), (41958385109/78125000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(19476887043/50000000000:ℚ), (3898217460847/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5471060452779/10000000000000:ℚ), (5496886212909/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(198824740903/2500000000000:ℚ), (160143055627/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-443255519367/5000000000000:ℚ), (-443071068443/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2712169709127/10000000000000:ℚ), (-2708271905857/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1017574140373/10000000000000:ℚ), (-203201229723/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1225409305401/1250000000000:ℚ), (1960862714903/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26653288458509, 20000000000000, 1⟩ ⟨26656058229059, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1352735964361/1250000000000:ℚ), (-10819280591823/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-17953954693/5000000000000:ℚ), (-4459382407/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-17953954693/2500000000000:ℚ), (-4459382407/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(57656514603803/10000000000000:ℚ), (57781538869453/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(57584698785031/10000000000000:ℚ), (57710188750941/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(703972942647/40000000000:ℚ), (176557108709911/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1055170536883/500000000000:ℚ), (2121697089747/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21188430106651/10000000000000:ℚ), (21210108868063/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨83215040244489, 80000000000000, 3⟩ ⟨41697817914257, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-106698130403/10000000000000:ℚ), (28540790819/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(164235171793/10000000000000:ℚ), (166842294859/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(63975797789/10000000000000:ℚ), (65038754703/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35001545721/10000000000000:ℚ), (8937765851/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101782539153/10000000000000:ℚ), (30523112957/50000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4424742323471/5000000000000:ℚ), (4434684629453/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(535629123071/500000000000:ℚ), (10850428505707/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9480083402143/10000000000000:ℚ), (1202955712931/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1189385618483/1250000000000:ℚ), (2414849191713/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(748312561949/2500000000000:ℚ), (3021575803767/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15745236204237/5000000000000:ℚ), (2016912212311/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-488944257559/2500000000000:ℚ), (-1943592090537/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1644718882533, 1000000000000, -1⟩ ⟨4116810460123, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-269950378179/2500000000000:ℚ), (-1068432177069/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1651758876483/5000000000000:ℚ), (-3265395841167/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(329/160:ℚ), (659/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6684672779103/10000000000000:ℚ), (3352769728339/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1644718882533/2000000000000:ℚ) (6684672779103,6688759568322)) (right:=powerIntervalFromScaled (4116810460123/5000000000000:ℚ) (6701467932812,6705539456678)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(20054018337309/10000000000000:ℚ), (10058309185017/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23420136123/10000000000:ℚ), (-5829853544619/2500000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1937150471459/1250000000000:ℚ), (3880271748801/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15112491561743/10000000000000:ℚ), (-15024343453317/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-637681669327/2500000000000:ℚ), (-2535327229007/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1937150471459, 1250000000000, -1⟩ ⟨3880271748801, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-196518192699/156250000000:ℚ), (-12473616776009/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(596474222709/2500000000000:ℚ), (480429166881/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(883189539877/5000000000000:ℚ), (355281117467/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(81247120407/500000000000:ℚ), (1635128235079/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2056527651769/10000000000000:ℚ), (-1013445444111/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(329369239067/10000000000000:ℚ), (375254946183/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(7906255519/1250000000000:ℚ), (4007155979/625000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(7906255519/625000000000:ℚ), (4007155979/312500000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(25686019647811/10000000000000:ℚ), (29664401915769/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1644718882533/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14528939547221/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2301175259097/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15745236204237/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29664401915769/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1644718882533/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14528939547221/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2301175259097/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15745236204237/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29664401915769/10000000000000 : ℝ)≤(15745236204237/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell19 (p : ℝ) (ha : (979/320 : ℝ)≤p) (hb : p≤(49/16 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(979/320:ℚ), (49/16:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(16/49:ℚ), (320/979:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(19/2937:ℚ), (1/147:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(97037793667/5000000000000:ℚ), (102040816327/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4106794183673/5000000000000:ℚ), (4111797206333/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(332525992027/500000000000:ℚ), (415830528657/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6650519840540,6653288458512)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6650519840540,6653288458512)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(8512576309/5000000000000:ℚ), (428406883/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (17025152618,17136275320)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (17025152618,17136275320)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(83361139581883/10000000000000:ℚ), (16708380518839/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83361139581883,83541902594195)) (right:=powerIntervalFromScaled (2:ℚ) (83361139581883,83541902594195)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(342087438817/625000000000:ℚ), (5497203771677/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4106794183673/5000000000000:ℚ) (5473399021072,5476766114489)) (right:=powerIntervalFromScaled (4111797206333/5000000000000:ℚ) (5493845015411,5497203771677)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1332525992027/500000000000:ℚ), (1665830528657/625000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(8512576309/2500000000000:ℚ), (428406883/125000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(83395189887119/10000000000000:ℚ), (16715235028967/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(967087438817/625000000000:ℚ), (15497203771677/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(967087438817/1250000000000:ℚ), (7748601885839/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3443070747111/2500000000000:ℚ), (13777254213999/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1332525992027/500000000000:ℚ) (13772282988444,13776786417059)) (right:=powerIntervalFromScaled (1665830528657/625000000000:ℚ) (13772750155272,13777254213999)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994262214993/5000000000000:ℚ), (20016848733211/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83395189887119/10000000000000:ℚ) (19988524429986,20002669899738)) (right:=powerIntervalFromScaled (16715235028967/2000000000000:ℚ) (20002678773400,20016848733211)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(574715461271/625000000000:ℚ), (1150106465693/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (967087438817/1250000000000:ℚ) (9195447380336,9196234437173)) (right:=powerIntervalFromScaled (7748601885839/10000000000000:ℚ) (9200068990649,9200851725544)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2901670263103/2000000000000:ℚ), (3633538598867/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3578777548187/2500000000000:ℚ), (2864071314999/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14315110192748,14320356574995)) (right:=powerIntervalFromScaled (3:ℚ) (14315110192748,14320356574995)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16100204433783/10000000000000:ℚ), (16106105039897/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5366734811261/10000000000000:ℚ), (2684350839983/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895358776067/10000000000000:ℚ), (97454824383/250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1366461401133/2500000000000:ℚ), (1098329736897/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(99893534307/1250000000000:ℚ), (50284538729/625000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-110767767111/1250000000000:ℚ), (-885773388551/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-135690514711/500000000000:ℚ), (-1354956480299/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-509147722157/5000000000000:ℚ), (-63545464681/625000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9802235636391/10000000000000:ℚ), (9803274443211/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1332525992027, 1000000000000, 1⟩ ⟨1665830528657, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-432862795501/400000000000:ℚ), (-10818963071287/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-35675059263/10000000000000:ℚ), (-8860929771/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-35675059263/5000000000000:ℚ), (-8860929771/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(28890769434721/5000000000000:ℚ), (11581366848357/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(14427547187729/2500000000000:ℚ), (57835946803617/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(176557108709833/10000000000000:ℚ), (88561293543039/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10562645897821/5000000000000:ℚ), (21238945234831/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21210055394929/10000000000000:ℚ), (4246346800349/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨83395189887119, 80000000000000, 3⟩ ⟨16715235028967, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-106442206103/10000000000000:ℚ), (14444919951/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(41138249789/2500000000000:ℚ), (33431963079/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(64099296939/10000000000000:ℚ), (65162121813/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17517843021/5000000000000:ℚ), (17892374027/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(152545175617/250000000000:ℚ), (6104641223933/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8852715997353/10000000000000:ℚ), (8872579807759/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(334766277037/312500000000:ℚ), (10850459727427/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9483490483519/10000000000000:ℚ), (1203394623531/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9518526169561/10000000000000:ℚ), (4831470868151/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1493773408629/5000000000000:ℚ), (3015820527381/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(31561978185177/10000000000000:ℚ), (16172033992041/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1967951922599/10000000000000:ℚ), (-977888515117/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4106794183673, 2500000000000, -1⟩ ⟨4111797206333, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-54091163657/500000000000:ℚ), (-1070474808271/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-414135471749/1250000000000:ℚ), (-1637491933277/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(659/320:ℚ), (33/16:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6663834095743/10000000000000:ℚ), (6684672779107/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4106794183673/5000000000000:ℚ) (6663834095743,6667933514008)) (right:=powerIntervalFromScaled (4111797206333/5000000000000:ℚ) (6680588486890,6684672779107)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19991502287229/10000000000000:ℚ), (20054018337321/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23367102111313/10000000000000:ℚ), (-23266486153783/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(967087438817/625000000000:ℚ), (7748601885839/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-471920836517/312500000000:ℚ), (-15013344663057/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1283049580813/5000000000000:ℚ), (-2550726677303/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨967087438817, 625000000000, -1⟩ ⟨7748601885839, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12550740091241/10000000000000:ℚ), (-12447245501431/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(299680602921/1250000000000:ℚ), (150853616187/625000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(888202793667/5000000000000:ℚ), (893205816327/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(816742205223/5000000000000:ℚ), (410912713821/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1031451734271/5000000000000:ℚ), (-1016619073979/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(167270677413/5000000000000:ℚ), (190209855517/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(7982974557/1250000000000:ℚ), (64730491781/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(7982974557/625000000000:ℚ), (64730491781/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(25841094793303/10000000000000:ℚ), (29783674957071/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4106794183673/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3633538598867/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1150106465693/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (31561978185177/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(29783674957071/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4106794183673/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3633538598867/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1150106465693/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(31561978185177/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (29783674957071/10000000000000 : ℝ)≤(31561978185177/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell20 (p : ℝ) (ha : (49/16 : ℝ)≤p) (hb : p≤(981/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(49/16:ℚ), (981/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/981:ℚ), (16/49:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/147:ℚ), (7/981:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(204081632653/10000000000000:ℚ), (13379204893/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(512725170107/625000000000:ℚ), (8213588367347/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6647752374671/10000000000000:ℚ), (6650519840543/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6647752374671,6650519840543)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6647752374671,6650519840543)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(16914750511/10000000000000:ℚ), (17025152621/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16914750511,17025152621)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16914750511,17025152621)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(5221368912137/625000000000:ℚ), (2616345549341/312500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83541902594192,83723057578912)) (right:=powerIntervalFromScaled (2:ℚ) (83541902594192,83723057578912)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2724836317359/5000000000000:ℚ), (5473399021077/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (512725170107/625000000000:ℚ) (5449672634718,5453045862105)) (right:=powerIntervalFromScaled (8213588367347/10000000000000:ℚ) (5470033997735,5473399021077)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26647752374671/10000000000000:ℚ), (26650519840543/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(16914750511/5000000000000:ℚ), (17025152621/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(41787866047607/5000000000000:ℚ), (41878553942077/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7724836317359/5000000000000:ℚ), (15473399021077/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7724836317359/10000000000000:ℚ), (7736699510539/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13767323831879/10000000000000:ℚ), (13772282988447/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26647752374671/10000000000000:ℚ) (13767323831879,13771815983354)) (right:=powerIntervalFromScaled (26650519840543/10000000000000:ℚ) (13767790208739,13772282988447)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994256568991/5000000000000:ℚ), (2502101048839/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41787866047607/5000000000000:ℚ) (19988513137982,20002644148967)) (right:=powerIntervalFromScaled (41878553942077/5000000000000:ℚ) (20002652939821,20016808390712)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(2297906896489/2500000000000:ℚ), (1149627494571/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7724836317359/10000000000000:ℚ) (9191627585956,9192417407149)) (right:=powerIntervalFromScaled (7736699510539/10000000000000:ℚ) (9196234437172,9197019956568)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1814197504033/1250000000000:ℚ), (14539360470597/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(572395056907/400000000000:ℚ), (14315110192751/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14309876422675,14315110192751)) (right:=powerIntervalFromScaled (3:ℚ) (14309876422675,14315110192751)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8047159006291/5000000000000:ℚ), (4025051108447/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(268238633543/500000000000:ℚ), (5366734811263/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(779068027481/2000000000000:ℚ), (3898168501591/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5460639529403/10000000000000:ℚ), (685802495967/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(100372505429/1250000000000:ℚ), (202093103511/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-885773388553/10000000000000:ℚ), (-442702396831/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2715449044283/10000000000000:ℚ), (-2711552180589/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-203803233091/2000000000000:ℚ), (-254362034663/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2450299288499/2500000000000:ℚ), (4901117818197/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26647752374671, 20000000000000, 1⟩ ⟨26650519840543, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10821251801849/10000000000000:ℚ), (-1352330661581/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-35443719091/10000000000000:ℚ), (-35213879073/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-35443719091/5000000000000:ℚ), (-35213879073/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(57906834241773/10000000000000:ℚ), (29016200654343/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(57835946803591/10000000000000:ℚ), (2898098677527/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(177122587085997/10000000000000:ℚ), (1421517401327/80000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(422943417127/200000000000:ℚ), (4252183515747/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2123168099013/1000000000000:ℚ), (4250671888737/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨41787866047607, 40000000000000, 3⟩ ⟨41878553942077, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-21237717467/2000000000000:ℚ), (5847317721/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(5152221401/312500000000:ℚ), (83738797017/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(1003482741/156250000000:ℚ), (65285588179/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(2191863009/625000000000:ℚ), (1790920773/500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6101831498409/10000000000000:ℚ), (1220931972519/2000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4427970989777/5000000000000:ℚ), (4437892514633/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712456705313/10000000000000:ℚ), (5425244195227/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9486889504073/10000000000000:ℚ), (4815330120811/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9521959312217/10000000000000:ℚ), (4833239328541/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2981858407007/10000000000000:ℚ), (1505040203119/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(7908392822733/2500000000000:ℚ), (32417631348179/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1980116789063/10000000000000:ℚ), (-1967951922597/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨512725170107, 312500000000, -1⟩ ⟨8213588367347, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-67737308093/625000000000:ℚ), (-1072469373901/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1661257480981/5000000000000:ℚ), (-3284437457571/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(33/16:ℚ), (661/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6643023583157/10000000000000:ℚ), (1665958523937/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (512725170107/625000000000:ℚ) (6643023583157,6647135468508)) (right:=powerIntervalFromScaled (8213588367347/10000000000000:ℚ) (6659737197789,6663834095748)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19929070749471/10000000000000:ℚ), (4997875571811/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11657008624603/5000000000000:ℚ), (-11606754103521/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7724836317359/5000000000000:ℚ), (7736699510539/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7545149272877/5000000000000:ℚ), (-300044071447/200000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1290722295631/5000000000000:ℚ), (-1283049580811/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7724836317359, 5000000000000, -1⟩ ⟨7736699510539, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3131049846033/2500000000000:ℚ), (-388148718159/312500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(301117516287/1250000000000:ℚ), (606279310533/2500000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1786411632653/10000000000000:ℚ), (112274829893/625000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(51312595133/312500000000:ℚ), (826075080917/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1034592901967/5000000000000:ℚ), (-2039492405891/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(169877163181/5000000000000:ℚ), (385624836241/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(12895539003/2000000000000:ℚ), (65346595979/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(12895539003/1000000000000:ℚ), (65346595979/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1624770585177/625000000000:ℚ), (934491852549/312500000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (512725170107/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14539360470597/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1149627494571/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (7908392822733/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(934491852549/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(512725170107/625000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14539360470597/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1149627494571/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(7908392822733/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (934491852549/312500000000 : ℝ)≤(7908392822733/2500000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell21 (p : ℝ) (ha : (981/320 : ℝ)≤p) (hb : p≤(491/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(981/320:ℚ), (491/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/491:ℚ), (320/981:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(7/981:ℚ), (11/1473:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(214067278287/10000000000000:ℚ), (224032586559/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8193637413441/10000000000000:ℚ), (8203602721713/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(332249303021/500000000000:ℚ), (3323876187337/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6644986060420,6647752374674)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6644986060420,6647752374674)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(16805064321/10000000000000:ℚ), (8457375257/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16805064321,16914750514)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16805064321,16914750514)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(83723057578909/10000000000000:ℚ), (83904605386003/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83723057578909,83904605386003)) (right:=powerIntervalFromScaled (2:ℚ) (83723057578909,83904605386003)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5426024503097/10000000000000:ℚ), (5449672634723/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8193637413441/10000000000000:ℚ) (5426024503097,5429403715788)) (right:=powerIntervalFromScaled (8203602721713/10000000000000:ℚ) (5446301493999,5449672634723)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1332249303021/500000000000:ℚ), (13323876187337/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(16805064321/5000000000000:ℚ), (8457375257/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(83756667707551/10000000000000:ℚ), (83938434887031/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15426024503097/10000000000000:ℚ), (15449672634723/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1928253062887/2500000000000:ℚ), (3862418158681/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6881188350573/5000000000000:ℚ), (13767323831883/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1332249303021/500000000000:ℚ) (13762376701146,13766857616479)) (right:=powerIntervalFromScaled (13323876187337/5000000000000:ℚ) (13762842290189,13767323831883)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988502067173/10000000000000:ℚ), (20016768330079/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83756667707551/10000000000000:ℚ) (19988502067173,20002618649260)) (right:=powerIntervalFromScaled (83938434887031/10000000000000:ℚ) (20002627358082,20016768330079)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9187825296431/10000000000000:ℚ), (2298301421851/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1928253062887/2500000000000:ℚ) (9187825296431,9188617858416)) (right:=powerIntervalFromScaled (3862418158681/5000000000000:ℚ) (9192417407147,9193205687404)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3629699989493/2500000000000:ℚ), (14544557793141/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(894040951231/625000000000:ℚ), (7154938211339/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14304655219696,14309876422678)) (right:=powerIntervalFromScaled (3:ℚ) (14304655219696,14309876422678)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(2011055715699/1250000000000:ℚ), (8047159006293/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(670351905233/1250000000000:ℚ), (2682386335431/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(973830373163/2500000000000:ℚ), (487268004953/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5455442206859/10000000000000:ℚ), (1370300010507/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(201698578149/2500000000000:ℚ), (812174703569/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-13834449901/156250000000:ℚ), (-221259088039/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2717085960557/10000000000000:ℚ), (-1356594783539/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1019736304007/10000000000000:ℚ), (-203633652019/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(612509937247/625000000000:ℚ), (4900598576999/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1332249303021, 1000000000000, 1⟩ ⟨13323876187337, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2164186691601/2000000000000:ℚ), (-10818327256047/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-880346977/250000000000:ℚ), (-3498552949/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-880346977/125000000000:ℚ), (-3498552949/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(29016200654337/5000000000000:ℚ), (14539560164827/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(28980986775257/5000000000000:ℚ), (7261033700041/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(88844837582897/5000000000000:ℚ), (178258377336007/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(423380958687/200000000000:ℚ), (21282887943731/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4250661377921/2000000000000:ℚ), (21274985191221/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨83756667707551, 80000000000000, 3⟩ ⟨83938434887031, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-105937256871/10000000000000:ℚ), (14790527063/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(41297357169/2500000000000:ℚ), (33559126127/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(16086648297/2500000000000:ℚ), (4088072109/625000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17551956017/5000000000000:ℚ), (17926032813/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(762731995047/1250000000000:ℚ), (1526169626837/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1771832521221/2000000000000:ℚ), (8878984935867/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1339048749897/1250000000000:ℚ), (10850514512131/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9490280490271/10000000000000:ℚ), (4817077744981/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1905076880461/2000000000000:ℚ), (2417501888897/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2976184967237/10000000000000:ℚ), (3004355390073/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15852625880711/5000000000000:ℚ), (16245642764209/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-996135825499/5000000000000:ℚ), (-99005839453/500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8193637413441, 5000000000000, -1⟩ ⟨8203602721713, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-542861414869/5000000000000:ℚ), (-1074416221643/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3331811933759/10000000000000:ℚ), (-1646878614737/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(661/320:ℚ), (331/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(827780177061/1250000000000:ℚ), (3321511791581/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8193637413441/10000000000000:ℚ) (6622241416488,6626365607637)) (right:=powerIntervalFromScaled (8203602721713/10000000000000:ℚ) (6638914241403,6643023583162)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(2483340531183/1250000000000:ℚ), (9964535374743/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-4652176536649/2000000000000:ℚ), (-11580240739469/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1928253062887/1250000000000:ℚ), (3862418158681/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-188487340651/125000000000:ℚ), (-3747730134243/2500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2596762876151/10000000000000:ℚ), (-2581444591257/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1928253062887, 1250000000000, -1⟩ ⟨3862418158681, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12497542660823/10000000000000:ℚ), (-12394157660821/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(605095734447/2500000000000:ℚ), (2436524110707/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1796397278287/10000000000000:ℚ), (1806362586559/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(412624608897/2500000000000:ℚ), (1660626280427/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2075374778333/10000000000000:ℚ), (-2045653782961/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(69001631891/2000000000000:ℚ), (195435163873/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(65091706283/10000000000000:ℚ), (515334179/78125000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(65091706283/5000000000000:ℚ), (515334179/39062500000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(26151731784727/10000000000000:ℚ), (30024587621549/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8193637413441/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14544557793141/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2298301421851/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15852625880711/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(30024587621549/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8193637413441/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14544557793141/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2298301421851/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15852625880711/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (30024587621549/10000000000000 : ℝ)≤(15852625880711/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell22 (p : ℝ) (ha : (491/160 : ℝ)≤p) (hb : p≤(983/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(491/160:ℚ), (983/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/983:ℚ), (160/491:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(11/1473:ℚ), (23/2949:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(112016293279/5000000000000:ℚ), (233977619533/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8183692380467/10000000000000:ℚ), (4096818706721/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(664222089731/1000000000000:ℚ), (6644986060423/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6642220897310,6644986060423)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6642220897310,6644986060423)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(16696089409/10000000000000:ℚ), (4201266081/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16696089409,16805064324)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16696089409,16805064324)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(41952302693/5000000000:ℚ), (21021636716819/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83904605386000,84086546867276)) (right:=powerIntervalFromScaled (2:ℚ) (83904605386000,84086546867276)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(168826703621/312500000000:ℚ), (2713012251551/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8183692380467/10000000000000:ℚ) (5402454515872,5405839566283)) (right:=powerIntervalFromScaled (4096818706721/5000000000000:ℚ) (5422647393603,5426024503102)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(2664222089731/1000000000000:ℚ), (26644986060423/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(16696089409/5000000000000:ℚ), (4201266081/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(41968998782409/5000000000000:ℚ), (21030039248981/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(481326703621/312500000000:ℚ), (7713012251551/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(481326703621/625000000000:ℚ), (7713012251551/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13757441553291/10000000000000:ℚ), (275247534023/200000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2664222089731/1000000000000:ℚ) (13757441553291,13761911273284)) (right:=powerIntervalFromScaled (26644986060423/10000000000000:ℚ) (13757906356660,13762376701150)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(2498561401897/1250000000000:ℚ), (2001672854873/1000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41968998782409/5000000000000:ℚ) (19988491215176,20002593398141)) (right:=powerIntervalFromScaled (21030039248981/2500000000000:ℚ) (20002602025697,20016728548730)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(18368080939/20000000000:ℚ), (9189408876023/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (481326703621/625000000000:ℚ) (9184040469500,9184835748848)) (right:=powerIntervalFromScaled (7713012251551/10000000000000:ℚ) (9188617858415,9189408876023)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2904802222643/2000000000000:ℚ), (727487319179/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(285988930779/200000000000:ℚ), (14304655219699/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14299446538950,14304655219699)) (right:=powerIntervalFromScaled (3:ℚ) (14299446538950,14304655219699)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16082587522357/10000000000000:ℚ), (4022111431399/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1340215626863/2500000000000:ℚ), (2681407620933/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(973825710461/2500000000000:ℚ), (1949059794691/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(272512680821/500000000000:ℚ), (1095197777357/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(810591123977/10000000000000:ℚ), (1631919061/20000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-442518176079/5000000000000:ℚ), (-27645876999/312500000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1359360522143/5000000000000:ℚ), (-2714825121301/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-51022793009/500000000000:ℚ), (-127360974929/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4899560581097/5000000000000:ℚ), (4900079497977/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨2664222089731, 2000000000000, 1⟩ ⟨26644986060423, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5410307428067/5000000000000:ℚ), (-5409004480813/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-34985529497/10000000000000:ℚ), (-34758660677/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-34985529497/5000000000000:ℚ), (-34758660677/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(1817445020603/312500000000:ℚ), (58284352884079/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(29044134800151/5000000000000:ℚ), (2328593422509/400000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(89129188667963/5000000000000:ℚ), (89414348997123/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1324432690257/625000000000:ℚ), (21304856344251/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2127493309073/1000000000000:ℚ), (21296611241717/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨41968998782409, 40000000000000, 3⟩ ⟨21030039248981, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-21137639521/2000000000000:ℚ), (29923253521/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(165508030547/10000000000000:ℚ), (2626780079/156250000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(64470390173/10000000000000:ℚ), (65532818451/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35137997719/10000000000000:ℚ), (8971424639/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(3050940205309/5000000000000:ℚ), (1526174289539/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2215594472383/2500000000000:ℚ), (4441089769987/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10712320764021/10000000000000:ℚ), (2170107621931/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9493663468463/10000000000000:ℚ), (9637642759529/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4764400733091/5000000000000:ℚ), (1934705691617/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2970526448329/10000000000000:ℚ), (149932271441/500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15888509816133/5000000000000:ℚ), (32565030563949/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2004416529707/10000000000000:ℚ), (-398454330199/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8183692380467, 5000000000000, -1⟩ ⟨4096818706721, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-543800660231/5000000000000:ℚ), (-67269731111/625000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-668195061259/2000000000000:ℚ), (-66058875951/200000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(331/160:ℚ), (663/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3300743884733/5000000000000:ℚ), (1655560354123/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8183692380467/10000000000000:ℚ) (6601487769466,6605624105795)) (right:=powerIntervalFromScaled (4096818706721/5000000000000:ℚ) (6618119792203,6622241416492)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9902231654199/5000000000000:ℚ), (4966681062369/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23207699555771/10000000000000:ℚ), (-5776851776487/2500000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(481326703621/312500000000:ℚ), (7713012251551/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15067533250533/10000000000000:ℚ), (-14979495916981/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-326506740859/1250000000000:ℚ), (-1298381438073/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨481326703621, 312500000000, -1⟩ ⟨7713012251551, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12470770374387/10000000000000:ℚ), (-12367441990109/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2431773371931/10000000000000:ℚ), (4895757183/20000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(903181293279/5000000000000:ℚ), (1816307619533/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1658970709753/10000000000000:ℚ), (1669079336053/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-260183814207/1250000000000:ℚ), (-128232650101/625000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(14012114331/400000000000:ℚ), (99039047471/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(65705797027/10000000000000:ℚ), (33289497771/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(65705797027/5000000000000:ℚ), (33289497771/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(6576827560691/2500000000000:ℚ), (15073106476481/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8183692380467/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(727487319179/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9189408876023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15888509816133/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(15073106476481/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8183692380467/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (727487319179/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9189408876023/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15888509816133/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (15073106476481/5000000000000 : ℝ)≤(15888509816133/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell23 (p : ℝ) (ha : (983/320 : ℝ)≤p) (hb : p≤(123/40 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(983/320:ℚ), (123/40:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(40/123:ℚ), (320/983:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(23/2949:ℚ), (1/123:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(58494404883/2500000000000:ℚ), (9756097561/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(326950702439/400000000000:ℚ), (2045923095117/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6639456884861/10000000000000:ℚ), (6642220897313/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6639456884861,6642220897313)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6639456884861,6642220897313)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(414695529/250000000000:ℚ), (4174022353/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16587821160,16696089412)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16587821160,16696089412)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(84086546867273/10000000000000:ℚ), (21067220719097/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84086546867273,84268882876388)) (right:=powerIntervalFromScaled (2:ℚ) (84086546867273,84268882876388)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5378962561889/10000000000000:ℚ), (5402454515877/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (326950702439/400000000000:ℚ) (5378962561889,5382353303510)) (right:=powerIntervalFromScaled (2045923095117/2500000000000:ℚ) (5399071585131,5402454515877)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26639456884861/10000000000000:ℚ), (26642220897313/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(414695529/125000000000:ℚ), (4174022353/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(84119722509593/10000000000000:ℚ), (21075568763803/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15378962561889/10000000000000:ℚ), (15402454515877/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(480592580059/625000000000:ℚ), (7701227257939/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3438129586391/2500000000000:ℚ), (2751488310659/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26639456884861/10000000000000:ℚ) (13752518345564,13756976910826)) (right:=powerIntervalFromScaled (26642220897313/10000000000000:ℚ) (13752982365393,13757441553295)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(1249280036227/625000000000:ℚ), (20016689044107/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84119722509593/10000000000000:ℚ) (19988480579632,20002568393153)) (right:=powerIntervalFromScaled (21075568763803/2500000000000:ℚ) (20002576940205,20016689044107)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9180273062933/10000000000000:ℚ), (918562948043/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (480592580059/625000000000:ℚ) (9180273062933,9181071036345)) (right:=powerIntervalFromScaled (7701227257939/10000000000000:ℚ) (9184835748846,9185629480430)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2905842703703/2000000000000:ℚ), (7277463131167/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7147125167893/5000000000000:ℚ), (14299446538953/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14294250335786,14299446538953)) (right:=powerIntervalFromScaled (3:ℚ) (14294250335786,14299446538953)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8038371676329/5000000000000:ℚ), (16082587522361/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2679457225443/5000000000000:ℚ), (2680431253727/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1947642092509/5000000000000:ℚ), (389809515083/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2722536868833/5000000000000:ℚ), (1094157296297/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(81437051957/1000000000000:ℚ), (819726937067/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-88466806397/1000000000000:ℚ), (-221074982259/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-680088574177/2500000000000:ℚ), (-2716458844507/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-510587417091/5000000000000:ℚ), (-1631370811/16000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4899041826327/5000000000000:ℚ), (2449780290549/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26639456884861, 20000000000000, 1⟩ ⟨26642220897313, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5410147998189/5000000000000:ℚ), (-10817690409529/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-8689665171/2500000000000:ℚ), (-17266631513/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-8689665171/1250000000000:ℚ), (-17266631513/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(14571088221017/2500000000000:ℚ), (5841073857471/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(582148355627/100000000000:ℚ), (29170836024329/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(178828697994169/10000000000000:ℚ), (22425080193703/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21212796199989/10000000000000:ℚ), (21326822794639/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10648279795451/5000000000000:ℚ), (266477969907/125000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨84119722509593, 80000000000000, 3⟩ ⟨21075568763803, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-105441392571/10000000000000:ℚ), (30263203737/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(165826890303/10000000000000:ℚ), (168432477153/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(16148571581/2500000000000:ℚ), (16414145561/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17586032603/5000000000000:ℚ), (35919314257/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(610190484917/1000000000000:ℚ), (3052357907491/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(354623513693/400000000000:ℚ), (8885368853957/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5356124508479/5000000000000:ℚ), (2170111840023/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(949703846487/1000000000000:ℚ), (1205140259559/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2383052632519/2500000000000:ℚ), (9677041390729/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2964882800861/10000000000000:ℚ), (14964752363/50000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(318488749391/100000000000:ℚ), (8159716623469/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-201655144643/1000000000000:ℚ), (-400883305941/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨326950702439, 200000000000, -1⟩ ⟨2045923095117, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1089432746827/10000000000000:ℚ), (-1078168147171/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1675002848247/5000000000000:ℚ), (-331199777709/1000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(663/320:ℚ), (83/40:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(658076281441/1000000000000:ℚ), (6601487769471/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (326950702439/400000000000:ℚ) (6580762814410,6584911135971)) (right:=powerIntervalFromScaled (2045923095117/2500000000000:ℚ) (6597354023249,6601487769471)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(1974228844323/1000000000000:ℚ), (19804463308413/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23154469004907/10000000000000:ℚ), (-144089288877/62500000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(480592580059/312500000000:ℚ), (7701227257939/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7527968454221/5000000000000:ℚ), (-14967930076699/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-52546353093/200000000000:ℚ), (-2612053926867/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨480592580059, 312500000000, -1⟩ ⟨7701227257939, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-497755319263/400000000000:ℚ), (-12340612422049/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(244311155871/1000000000000:ℚ), (2459180811201/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(454076904883/2500000000000:ℚ), (73049297561/400000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(833709995679/5000000000000:ℚ), (1677509453003/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1043736566683/5000000000000:ℚ), (-514424596453/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(1389212599/39062500000:ℚ), (401482425389/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(33159967157/5000000000000:ℚ), (4199701571/625000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(33159967157/2500000000000:ℚ), (4199701571/312500000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(6615768170733/2500000000000:ℚ), (3026860849169/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (326950702439/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7277463131167/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(918562948043/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (318488749391/100000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3026860849169/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(326950702439/400000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7277463131167/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (918562948043/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(318488749391/100000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3026860849169/1000000000000 : ℝ)≤(318488749391/100000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower300RateCell24 (p : ℝ) (ha : (123/40 : ℝ)≤p) (hb : p≤(197/64 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(123/40:ℚ), (197/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(64/197:ℚ), (40/123:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/123:ℚ), (5/591:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(15243902439/625000000000:ℚ), (253807106599/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8163862893401/10000000000000:ℚ), (510860472561/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(3318347011297/5000000000000:ℚ), (51870756913/78125000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6636694022594,6639456884864)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6636694022594,6639456884864)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(1030015937/625000000000:ℚ), (16587821163/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16480254992,16587821163)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16480254992,16587821163)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(16853776575277/2000000000000:ℚ), (42225807134423/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84268882876385,84451614268846)) (right:=powerIntervalFromScaled (2:ℚ) (84268882876385,84451614268846)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2677774264591/5000000000000:ℚ), (2689481280947/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8163862893401/10000000000000:ℚ) (5355548529182,5358944816576)) (right:=powerIntervalFromScaled (510860472561/625000000000:ℚ) (5375573956352,5378962561894)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(13318347011297/5000000000000:ℚ), (208120756913/78125000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(1030015937/312500000000:ℚ), (16587821163/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(84301843386369/10000000000000:ℚ), (21121197477793/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7677774264591/5000000000000:ℚ), (7689481280947/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7677774264591/10000000000000:ℚ), (7689481280947/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6873803517709/5000000000000:ℚ), (429766198299/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13318347011297/5000000000000:ℚ) (13747607035418,13752054486362)) (right:=powerIntervalFromScaled (208120756913/78125000000:ℚ) (13748070273831,13752518345568)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994235079103/5000000000000:ℚ), (250208122671/125000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84301843386369/10000000000000:ℚ) (19988470158206,20002543631868)) (right:=powerIntervalFromScaled (21121197477793/2500000000000:ℚ) (20002552099170,20016649813680)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(917652303453/1000000000000:ℚ), (286933358083/312500000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7677774264591/10000000000000:ℚ) (9176523034530,9177323678840)) (right:=powerIntervalFromScaled (7689481280947/10000000000000:ℚ) (9181071036343,9181867458656)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2906881438867/2000000000000:ℚ), (1820012181221/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14289066565763/10000000000000:ℚ), (14294250335789/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14289066565763,14294250335789)) (right:=powerIntervalFromScaled (3:ℚ) (14289066565763,14294250335789)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16070913166513/10000000000000:ℚ), (8038371676331/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(334810690969/625000000000:ℚ), (669864306361/1250000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895265522209/10000000000000:ℚ), (974517680983/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(679987818779/1250000000000:ℚ), (1093118561133/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(25566641917/312500000000:ℚ), (82347696547/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-442149964519/5000000000000:ℚ), (-441965973647/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2721985719071/10000000000000:ℚ), (-2718090737929/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-40875729049/400000000000:ℚ), (-1020325132631/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9797046467263/10000000000000:ℚ), (612380228291/625000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨13318347011297, 10000000000000, 1⟩ ⟨208120756913, 156250000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10819976878881/10000000000000:ℚ), (-5408685799947/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-34533263033/10000000000000:ℚ), (-34309326999/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-34533263033/5000000000000:ℚ), (-34309326999/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(29205369287349/5000000000000:ℚ), (1829293697631/312500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7292709006079/1250000000000:ℚ), (29234389835097/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(179400641549543/10000000000000:ℚ), (44993553105579/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21234667416249/10000000000000:ℚ), (2134878730913/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21318186387541/10000000000000:ℚ), (10669932120579/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨84301843386369, 80000000000000, 3⟩ ⟨21121197477793, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-105196824909/10000000000000:ℚ), (30600921589/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(830730039/50000000000:ℚ), (42187821697/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(64718281583/10000000000000:ℚ), (32890222533/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17603057251/5000000000000:ℚ), (35952912731/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1525482319017/2500000000000:ℚ), (6104734477791/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(443439623847/500000000000:ℚ), (111106911127/125000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2142434954997/2000000000000:ℚ), (1085057780047/1000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1900081101121/2000000000000:ℚ), (2411148366707/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9535611620107/10000000000000:ℚ), (9680546379559/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1479626987801/5000000000000:ℚ), (1493635235867/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(7980204429373/2500000000000:ℚ), (6542558671457/2000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-253584552793/1250000000000:ℚ), (-504137861607/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8163862893401, 5000000000000, -1⟩ ⟨510860472561, 312500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1091217452599/10000000000000:ℚ), (-1079973913293/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1679451860641/5000000000000:ℚ), (-26567358267/80000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(83/40:ℚ), (133/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6560066722227/10000000000000:ℚ), (1316152562883/2000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8163862893401/10000000000000:ℚ) (6560066722227,6564226869742)) (right:=powerIntervalFromScaled (510860472561/625000000000:ℚ) (6576617106188,6580762814415)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19680200166681/10000000000000:ℚ), (3948457688649/2000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-23101192164527/10000000000000:ℚ), (-2875139993757/1250000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7677774264591/5000000000000:ℚ), (7689481280947/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1880524824677/1250000000000:ℚ), (-2991244676939/2000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1321276985677/5000000000000:ℚ), (-1313658827323/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7677774264591, 5000000000000, -1⟩ ⟨7689481280947, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1241688094277/1000000000000:ℚ), (-12313669413341/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(76699925751/312500000000:ℚ), (247043089641/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(114139527439/625000000000:ℚ), (1836137106599/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(167584640431/1000000000000:ℚ), (210739594359/1250000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2093382762467/10000000000000:ℚ), (-103179093051/500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(72202972313/2000000000000:ℚ), (40684903539/1000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(836676069/125000000000:ℚ), (33905715633/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(836676069/62500000000:ℚ), (33905715633/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(26619026823727/10000000000000:ℚ), (30391767679297/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8163862893401/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1820012181221/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(286933358083/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (7980204429373/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(30391767679297/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8163862893401/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1820012181221/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (286933358083/312500000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(7980204429373/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (30391767679297/10000000000000 : ℝ)≤(7980204429373/2500000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell25 (p : ℝ) (ha : (197/64 : ℝ)≤p) (hb : p≤(493/160 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(197/64:ℚ), (493/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/493:ℚ), (64/197:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(5/591:ℚ), (13/1479:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(126903553299/5000000000000:ℚ), (26369168357/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(815397831643/1000000000000:ℚ), (4081931446701/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6633932310031/10000000000000:ℚ), (6636694022597/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6633932310031,6636694022597)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6633932310031,6636694022597)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(16373386353/10000000000000:ℚ), (3296050999/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16373386353,16480254995)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16373386353,16480254995)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(84451614268843/10000000000000:ℚ), (84634741902011/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84451614268843,84634741902011)) (right:=powerIntervalFromScaled (2:ℚ) (84451614268843,84634741902011)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2666106152491/5000000000000:ℚ), (5355548529187/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (815397831643/1000000000000:ℚ) (5332212304982,5335613993777)) (right:=powerIntervalFromScaled (4081931446701/5000000000000:ℚ) (5352154394226,5355548529187)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26633932310031/10000000000000:ℚ), (26636694022597/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(16373386353/5000000000000:ℚ), (3296050999/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(84484361041549/10000000000000:ℚ), (84667702412001/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7666106152491/5000000000000:ℚ), (15355548529187/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7666106152491/10000000000000:ℚ), (3838887132297/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13742707580503/10000000000000:ℚ), (13747607035421/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26633932310031/10000000000000:ℚ) (13742707580503,13747143957354)) (right:=powerIntervalFromScaled (26636694022597/10000000000000:ℚ) (13743170039620,13747607035421)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994229974293/5000000000000:ℚ), (1000830542747/500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84484361041549/10000000000000:ℚ) (19988459948586,20002519111881)) (right:=powerIntervalFromScaled (84667702412001/10000000000000:ℚ) (20002527500179,20016610854940)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4586395171061/5000000000000:ℚ), (4589061384383/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7666106152491/10000000000000:ℚ) (9172790342122,9173593634292)) (right:=powerIntervalFromScaled (3838887132297/5000000000000:ℚ) (9177323678838,9178122768766)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14539592161083/10000000000000:ℚ), (7282629983097/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14283895184651/10000000000000:ℚ), (7144533282883/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14283895184651,14289066565766)) (right:=powerIntervalFromScaled (3:ℚ) (14283895184651,14289066565766)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(62754284821/39062500000:ℚ), (8035456583259/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(214201292189/400000000000:ℚ), (2678485527753/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1947623426727/5000000000000:ℚ), (974511577163/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2717370016903/5000000000000:ℚ), (5460407838917/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(410938615617/5000000000000:ℚ), (413604828939/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-27622873353/312500000000:ℚ), (-22089102967/250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1361807656303/5000000000000:ℚ), (-2719720802811/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1022611036517/10000000000000:ℚ), (-15953795733/156250000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1959201921191/2000000000000:ℚ), (1959409293453/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26633932310031, 20000000000000, 1⟩ ⟨26636694022597, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5409828751891/5000000000000:ℚ), (-10817052532867/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-17154663503/5000000000000:ℚ), (-17043421559/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-17154663503/2500000000000:ℚ), (-17043421559/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(2926869916209/500000000000:ℚ), (58664332726803/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7308597458771/1250000000000:ℚ), (58596159040567/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(35994842484447/2000000000000:ℚ), (45137353760937/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(425130734141/200000000000:ℚ), (10685374950931/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21339813478089/10000000000000:ℚ), (10680745592471/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨84484361041549, 80000000000000, 3⟩ ⟨84667702412001, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-26238619473/2500000000000:ℚ), (30936423773/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(166465382899/10000000000000:ℚ), (33814070763/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(32421187947/5000000000000:ℚ), (3295220343/500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(7048029123/2000000000000:ℚ), (1124577937/312500000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1525488422837/2500000000000:ℚ), (3052376573273/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8871991805801/10000000000000:ℚ), (8891731660889/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(428483922199/400000000000:ℚ), (2170118785511/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9503764616667/10000000000000:ℚ), (964805695651/1000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4769502381141/5000000000000:ℚ), (4842021725247/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(590727984701/2000000000000:ℚ), (2981605376731/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(15996424001523/5000000000000:ℚ), (32786811193297/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2040791478561/10000000000000:ℚ), (-1014338211171/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨815397831643, 500000000000, -1⟩ ⟨4081931446701, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1092955780139/10000000000000:ℚ), (-1081733338203/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1683834998777/5000000000000:ℚ), (-416213803957/1250000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(133/64:ℚ), (333/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6539399662417/10000000000000:ℚ), (820008340279/1250000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (815397831643/1000000000000:ℚ) (6539399662417,6543571477282)) (right:=powerIntervalFromScaled (4081931446701/5000000000000:ℚ) (6555909211254,6560066722232)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19618198987251/10000000000000:ℚ), (2460025020837/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-92191480657/40000000000:ℚ), (-22947909418907/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7666106152491/5000000000000:ℚ), (3838887132297/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3006463738669/2000000000000:ℚ), (-597775048551/400000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-20763771793/78125000000:ℚ), (-2642553971349/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7666106152491, 5000000000000, -1⟩ ⟨3838887132297, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3097441180499/2500000000000:ℚ), (-12286613424271/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1232815846851/5000000000000:ℚ), (1240814486817/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(918068553299/5000000000000:ℚ), (184602168357/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1684250071821/10000000000000:ℚ), (1694301364561/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2099199527507/10000000000000:ℚ), (-1034686477113/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(73286433239/2000000000000:ℚ), (25766001213/625000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(33774109161/5000000000000:ℚ), (68427581809/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(33774109161/2500000000000:ℚ), (68427581809/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(26775180161839/10000000000000:ℚ), (30515684177101/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (815397831643/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7282629983097/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4589061384383/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (15996424001523/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(30515684177101/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(815397831643/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7282629983097/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4589061384383/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(15996424001523/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (30515684177101/10000000000000 : ℝ)≤(15996424001523/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell26 (p : ℝ) (ha : (493/160 : ℝ)≤p) (hb : p≤(987/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(493/160:ℚ), (987/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/987:ℚ), (160/493:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(13/1479:ℚ), (3/329:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(263691683569/10000000000000:ℚ), (68389057751/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(2036028442249/2500000000000:ℚ), (8153978316431/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6631171746693/10000000000000:ℚ), (3316966155017/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6631171746693,6633932310034)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6631171746693,6633932310034)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(101670067/62500000000:ℚ), (4093346589/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16267210720,16373386356)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16267210720,16373386356)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(10579342737751/1250000000000:ℚ), (42409133317553/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84634741902008,84818266635106)) (right:=powerIntervalFromScaled (2:ℚ) (84634741902008,84818266635106)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(212358151029/400000000000:ℚ), (5332212304987/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2036028442249/2500000000000:ℚ) (5308953775725,5312360722612)) (right:=powerIntervalFromScaled (8153978316431/10000000000000:ℚ) (5328812784918,5332212304987)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26631171746693/10000000000000:ℚ), (13316966155017/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(101670067/31250000000:ℚ), (4093346589/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(10583409540431/1250000000000:ℚ), (42425506703909/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(612358151029/400000000000:ℚ), (15332212304987/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3827238443931/5000000000000:ℚ), (3833053076247/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13737819938673/10000000000000:ℚ), (13742707580507/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26631171746693/10000000000000:ℚ) (13737819938673,13742245281461)) (right:=powerIntervalFromScaled (13316966155017/5000000000000:ℚ) (13738281620601,13742707580507)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994224974243/5000000000000:ℚ), (10008286082703/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10583409540431/1250000000000:ℚ) (19988449948486,20002494830811)) (right:=powerIntervalFromScaled (42425506703909/5000000000000:ℚ) (20002503140844,20016572165406)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(916907494357/1000000000000:ℚ), (9174395368849/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3827238443931/5000000000000:ℚ) (9169074943570,9169880860694)) (right:=powerIntervalFromScaled (3833053076247/5000000000000:ℚ) (9173593634291,9174395368849)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3636192109777/2500000000000:ℚ), (7285206915931/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3569684037107/2500000000000:ℚ), (7141947592327/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14278736148428,14283895184654)) (right:=powerIntervalFromScaled (3:ℚ) (14278736148428,14283895184654)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(2007411818267/1250000000000:ℚ), (16065096914181/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1070619636409/2000000000000:ℚ), (5355032304727/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895228178789/10000000000000:ℚ), (779604380991/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2714793084069/5000000000000:ℚ), (1363807890223/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(825604631151/10000000000000:ℚ), (83092505643/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-441782059341/5000000000000:ℚ), (-88319644313/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-17032769241/62500000000:ℚ), (-1360674520197/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1023328265269/10000000000000:ℚ), (-127720017491/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9794973068661/10000000000000:ℚ), (9796009605957/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26631171746693, 20000000000000, 1⟩ ⟨13316966155017, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5409668935613/5000000000000:ℚ), (-10816733208589/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-54538949/16000000000:ℚ), (-2116612623/625000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-54538949/8000000000:ℚ), (-2116612623/312500000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(58664332726791/10000000000000:ℚ), (58791542378111/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(58596159040541/10000000000000:ℚ), (2348952430967/400000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(90274707521833/5000000000000:ℚ), (181126253856597/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21278404086453/10000000000000:ℚ), (21392710586869/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21361440860011/10000000000000:ℚ), (10691559210683/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨10583409540431, 10000000000000, 3⟩ ⟨42425506703909, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-104714334913/10000000000000:ℚ), (15634863429/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(33357003091/2000000000000:ℚ), (169389678093/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(162416423/25000000000:ℚ), (4126779223/625000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35274158551/10000000000000:ℚ), (1801002901/500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1220395619009/2000000000000:ℚ), (6104771821211/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8875185841293/10000000000000:ℚ), (4447452589207/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2678004718419/2500000000000:ℚ), (2712651899521/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9507115823931/10000000000000:ℚ), (4825756285657/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4771194991241/5000000000000:ℚ), (4843766314667/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2948040595723/10000000000000:ℚ), (371994392287/1250000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(16032482915629/5000000000000:ℚ), (32860920040887/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2052896636131/10000000000000:ℚ), (-2040791478559/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨2036028442249, 1250000000000, -1⟩ ⟨8153978316431, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-218929614081/2000000000000:ℚ), (-270861690639/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-844076285539/2500000000000:ℚ), (-26706962697/80000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(333/160:ℚ), (667/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3259380901539/5000000000000:ℚ), (3269699831211/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2036028442249/2500000000000:ℚ) (6518761803078,6522945127357)) (right:=powerIntervalFromScaled (8153978316431/10000000000000:ℚ) (6535230507274,6539399662422)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9778142704617/5000000000000:ℚ), (9809099493633/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11497252064711/5000000000000:ℚ), (-22894655746359/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3827238443931/2500000000000:ℚ), (3833053076247/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-15020297576367/10000000000000:ℚ), (-1866548617621/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-267294402227/1000000000000:ℚ), (-2657762789499/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3827238443931, 2500000000000, -1⟩ ⟨3833053076247, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3090633696717/2500000000000:ℚ), (-6129722459349/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2476813893453/10000000000000:ℚ), (249277516929/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1846021683569/10000000000000:ℚ), (463971557751/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1692631116409/10000000000000:ℚ), (425665851071/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2104923556579/10000000000000:ℚ), (-2075071793929/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(185945168437/5000000000000:ℚ), (417703375361/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(68162300697/10000000000000:ℚ), (69043644941/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(68162300697/5000000000000:ℚ), (69043644941/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(5386307996801/2000000000000:ℚ), (30640351857973/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2036028442249/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7285206915931/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9174395368849/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (16032482915629/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(30640351857973/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(2036028442249/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7285206915931/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9174395368849/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(16032482915629/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (30640351857973/10000000000000 : ℝ)≤(16032482915629/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell27 (p : ℝ) (ha : (987/320 : ℝ)≤p) (hb : p≤(247/80 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(987/320:ℚ), (247/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(80/247:ℚ), (320/987:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(3/329:ℚ), (7/741:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(273556231003/10000000000000:ℚ), (283400809717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8134269190283/10000000000000:ℚ), (8144113768997/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(3314206166051/5000000000000:ℚ), (828896468337/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6628412332102,6631171746696)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6628412332102,6631171746696)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(8080861799/5000000000000:ℚ), (16267210723/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16161723598,16267210723)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16161723598,16267210723)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(84818266635103/10000000000000:ℚ), (42501094664607/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84818266635103,85002189329214)) (right:=powerIntervalFromScaled (2:ℚ) (84818266635103,85002189329214)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2642886413533/5000000000000:ℚ), (530895377573/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8134269190283/10000000000000:ℚ) (5285772827066,5289184889794)) (right:=powerIntervalFromScaled (8144113768997/10000000000000:ℚ) (5305549013801,5308953775730)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(13314206166051/5000000000000:ℚ), (3328896468337/1250000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(8080861799/2500000000000:ℚ), (16267210723/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(84850590082299/10000000000000:ℚ), (4251736187533/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7642886413533/5000000000000:ℚ), (1530895377573/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7642886413533/10000000000000:ℚ), (1530895377573/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(549317762719/400000000000:ℚ), (3434454984669/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13314206166051/5000000000000:ℚ) (13732944067975,13737358416544)) (right:=powerIntervalFromScaled (3328896468337/1250000000000:ℚ) (13733404974817,13737819938676)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9994220077821/5000000000000:ℚ), (20016533742619/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84850590082299/10000000000000:ℚ) (19988440155642,20002470786300)) (right:=powerIntervalFromScaled (4251736187533/500000000000:ℚ) (20002479018801,20016533742619)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4582688398383/5000000000000:ℚ), (9170685217027/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7642886413533/10000000000000:ℚ) (9165376796766,9166185316067)) (right:=powerIntervalFromScaled (1530895377573/2000000000000:ℚ) (9169880860692,9170685217027)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14549936048709/10000000000000:ℚ), (3643889766743/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14273589413277/10000000000000:ℚ), (14278736148431/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14273589413277,14278736148431)) (right:=powerIntervalFromScaled (3:ℚ) (14273589413277,14278736148431)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(2006688251639/1250000000000:ℚ), (16059294546141/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5351168671037/10000000000000:ℚ), (5353098182047/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895209498249/10000000000000:ℚ), (1948998756403/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1356110233257/2500000000000:ℚ), (5450063951291/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(829314782973/10000000000000:ℚ), (417311601617/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-220799110783/2500000000000:ℚ), (-44141446029/500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-2726869018171/10000000000000:ℚ), (-2722975451913/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1024044912691/10000000000000:ℚ), (-511238385943/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4896968427657/5000000000000:ℚ), (9794973068663/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨13314206166051, 10000000000000, 1⟩ ⟨3328896468337, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5409508990677/5000000000000:ℚ), (-6760258517/6250000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-4233225247/1250000000000:ℚ), (-33646194191/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-4233225247/625000000000:ℚ), (-33646194191/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(58791542378099/10000000000000:ℚ), (58919027874973/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(58723810774147/10000000000000:ℚ), (58851735486591/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(181126253856509/10000000000000:ℚ), (3634094666297/200000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10650134784209/5000000000000:ℚ), (21414669378093/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2672883566349/1250000000000:ℚ), (10702372973953/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨84850590082299, 80000000000000, 3⟩ ⟨4251736187533, 4000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-3264886859/312500000000:ℚ), (31600847301/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(167104905327/10000000000000:ℚ), (84854629741/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(65090861443/10000000000000:ℚ), (66152627137/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35308153317/10000000000000:ℚ), (7210720969/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(3051001243597/5000000000000:ℚ), (6104790501751/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8878374595773/10000000000000:ℚ), (8898073454977/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(334748038991/312500000000:ℚ), (2170123765731/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(237761478829/250000000000:ℚ), (9654960336933/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9545767306477/10000000000000:ℚ), (4845506970889/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(294245594359/1000000000000:ℚ), (2970319707317/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(16068585618851/5000000000000:ℚ), (32935119939143/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1032495958017/5000000000000:ℚ), (-64153019879/312500000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8134269190283, 5000000000000, -1⟩ ⟨8144113768997, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1096294662949/10000000000000:ℚ), (-542557262801/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-211550610741/625000000000:ℚ), (-3346900114903/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(667/320:ℚ), (167/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6498153310909/10000000000000:ℚ), (3259380901541/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8134269190283/10000000000000:ℚ) (6498153310909,6502347987342)) (right:=powerIntervalFromScaled (8144113768997/10000000000000:ℚ) (6514581161671,6518761803082)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19494459932727/10000000000000:ℚ), (9778142704623/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11470547590551/5000000000000:ℚ), (-2284136004763/1000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7642886413533/5000000000000:ℚ), (1530895377573/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7504067815427/5000000000000:ℚ), (-2984052389503/2000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2688097583467/10000000000000:ℚ), (-534588804453/2000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7642886413533, 5000000000000, -1⟩ ⟨1530895377573, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12335191608589/10000000000000:ℚ), (-764510272753/625000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2487944348919/10000000000000:ℚ), (1251934804851/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1855886231003/10000000000000:ℚ), (1865730809717/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1700989659907/10000000000000:ℚ), (1711002995563/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1055277489657/5000000000000:ℚ), (-260084813769/1250000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(75477873921/2000000000000:ℚ), (8463821991/200000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(2751052037/400000000000:ℚ), (34829794569/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(2751052037/200000000000:ℚ), (34829794569/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(27088113372113/10000000000000:ℚ), (3076576479531/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8134269190283/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3643889766743/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9170685217027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (16068585618851/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3076576479531/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8134269190283/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3643889766743/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9170685217027/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(16068585618851/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3076576479531/1000000000000 : ℝ)≤(16068585618851/5000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell28 (p : ℝ) (ha : (247/80 : ℝ)≤p) (hb : p≤(989/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(247/80:ℚ), (989/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/989:ℚ), (80/247:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(7/741:ℚ), (29/2967:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(70850202429/2500000000000:ℚ), (73306370071/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(2031111129929/2500000000000:ℚ), (2033567297571/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(331282703289/500000000000:ℚ), (1325682466421/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6625654065780,6628412332105)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6625654065780,6628412332105)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(16056920523/10000000000000:ℚ), (16161723601/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (16056920523,16161723601)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (16056920523,16161723601)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(85002189329211/10000000000000:ℚ), (85186510847287/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85002189329211,85186510847287)) (right:=powerIntervalFromScaled (2:ℚ) (85002189329211,85186510847287)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5262669343871/10000000000000:ℚ), (5285772827071/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2031111129929/2500000000000:ℚ) (5262669343871,5266086381243)) (right:=powerIntervalFromScaled (2033567297571/2500000000000:ℚ) (5282362965471,5285772827071)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1331282703289/500000000000:ℚ), (5325682466421/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(16056920523/5000000000000:ℚ), (16161723601/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(85034303170257/10000000000000:ℚ), (85218834294489/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15262669343871/10000000000000:ℚ), (15285772827071/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1526266934387/2000000000000:ℚ), (238840200423/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13728079926657/10000000000000:ℚ), (6866472033989/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1331282703289/500000000000:ℚ) (13728079926657,13732483320659)) (right:=powerIntervalFromScaled (5325682466421/2000000000000:ℚ) (13728540060505,13732944067978)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4997107641953/2500000000000:ℚ), (4003299116829/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85034303170257/10000000000000:ℚ) (19988430567812,20002446976015)) (right:=powerIntervalFromScaled (85218834294489/10000000000000:ℚ) (20002455131709,20016495584145)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(916169585963/1000000000000:ℚ), (9166992271449/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1526266934387/2000000000000:ℚ) (9161695859630,9162506958458)) (right:=powerIntervalFromScaled (238840200423/312500000000:ℚ) (9166185316065,9166992271449)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7277547505061/5000000000000:ℚ), (7290347845833/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14268454935589/10000000000000:ℚ), (89209933833/62500000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14268454935589,14273589413280)) (right:=powerIntervalFromScaled (3:ℚ) (14268454935589,14273589413280)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(2005966408257/1250000000000:ℚ), (16053506013117/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(668655469419/1250000000000:ℚ), (5351168671039/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(389519081187/1000000000000:ℚ), (389797313217/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2709652154167/5000000000000:ℚ), (2722452494939/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(833007728551/10000000000000:ℚ), (83830414037/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-441414460291/5000000000000:ℚ), (-441230775483/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1364246566337/5000000000000:ℚ), (-2724600038607/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-64047561187/625000000000:ℚ), (-1023192822999/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4896450482923/5000000000000:ℚ), (2448484213829/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1331282703289, 1000000000000, 1⟩ ⟨5325682466421, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2704674458577/2500000000000:ℚ), (-2163218757769/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-33646194199/10000000000000:ℚ), (-16714005247/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-33646194199/5000000000000:ℚ), (-16714005247/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(58919027874961/10000000000000:ℚ), (59046789815541/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(58851735486563/10000000000000:ℚ), (58979933794553/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(181704733314763/10000000000000:ℚ), (182284857883791/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5330533291703/2500000000000:ℚ), (5359156572343/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1070234824397/500000000000:ℚ), (2678296720257/1250000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨85034303170257, 80000000000000, 3⟩ ⟨85218834294489, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-26060148811/2500000000000:ℚ), (3991225179/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(167425052373/10000000000000:ℚ), (170029097837/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(8151906571/1250000000000:ℚ), (33138442753/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35342129921/10000000000000:ℚ), (36087134461/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(610202686783/1000000000000:ℚ), (610480918813/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4440779040779/5000000000000:ℚ), (4450618251391/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10711853193601/10000000000000:ℚ), (542531381787/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1189224328751/1250000000000:ℚ), (1931680055787/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9549136759929/10000000000000:ℚ), (2423621853349/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(367110739829/1250000000000:ℚ), (2316171121/7812500000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(32209464257863/10000000000000:ℚ), (103154409147/31250000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-519269334799/2500000000000:ℚ), (-504148417/2441406250:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨2031111129929, 1250000000000, -1⟩ ⟨2033567297571, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-43915835837/400000000000:ℚ), (-16980265081/156250000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-212074031459/625000000000:ℚ), (-671060076001/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(167/80:ℚ), (669/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6477574351207/10000000000000:ℚ), (3249076655457/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2031111129929/2500000000000:ℚ) (6477574351207,6481780223205)) (right:=powerIntervalFromScaled (2033567297571/2500000000000:ℚ) (6493961340474,6498153310914)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19432723053621/10000000000000:ℚ), (9747229966371/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11443822218043/5000000000000:ℚ), (-11394011716813/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1526266934387/1000000000000:ℚ), (238840200423/156250000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7497916622717/5000000000000:ℚ), (-14907995618819/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2703223387573/10000000000000:ℚ), (-1344048791731/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1526266934387, 1000000000000, -1⟩ ⟨238840200423, 156250000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-3076933915493/2500000000000:ℚ), (-6102386115623/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2499023185653/10000000000000:ℚ), (251491242111/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(466432702429/2500000000000:ℚ), (468888870071/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(341865164691/2000000000000:ℚ), (429830064811/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-423218785381/2000000000000:ℚ), (-83447729377/400000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(95732314687/2500000000000:ℚ), (85743837337/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(34695093791/5000000000000:ℚ), (70275383177/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(34695093791/2500000000000:ℚ), (70275383177/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(27244907209081/10000000000000:ℚ), (15445958629899/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2031111129929/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7290347845833/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9166992271449/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (32209464257863/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(15445958629899/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(2031111129929/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7290347845833/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9166992271449/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(32209464257863/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (15445958629899/5000000000000 : ℝ)≤(32209464257863/10000000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell29 (p : ℝ) (ha : (989/320 : ℝ)≤p) (hb : p≤(99/32 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(989/320:ℚ), (99/32:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(32/99:ℚ), (320/989:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(29/2967:ℚ), (1/99:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(293225480283/10000000000000:ℚ), (303030303031/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8114639696969/10000000000000:ℚ), (8124444519717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(6622896947249/10000000000000:ℚ), (6625654065783/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6622896947249,6625654065783)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6622896947249,6625654065783)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(15952797059/10000000000000:ℚ), (8028460263/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15952797059,16056920526)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15952797059,16056920526)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(21296627711821/2500000000000:ℚ), (85371232054147/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85186510847284,85371232054147)) (right:=powerIntervalFromScaled (2:ℚ) (85186510847284,85371232054147)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(5239643210241/10000000000000:ℚ), (1315667335969/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8114639696969/10000000000000:ℚ) (5239643210241,5243065082108)) (right:=powerIntervalFromScaled (8124444519717/10000000000000:ℚ) (5259254523738,5262669343876)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(26622896947249/10000000000000:ℚ), (26625654065783/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(15952797059/5000000000000:ℚ), (8028460263/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(42609208220701/5000000000000:ℚ), (85403345895199/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(15239643210241/10000000000000:ℚ), (3815667335969/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(5952985629/7812500000:ℚ), (3815667335969/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6861613736581/5000000000000:ℚ), (13728079926661/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26622896947249/10000000000000:ℚ) (13723227473162,13727619952062)) (right:=powerIntervalFromScaled (26625654065783/10000000000000:ℚ) (13723686836101,13728079926661)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19988421182779/10000000000000:ℚ), (800658307503/400000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42609208220701/5000000000000:ℚ) (19988421182779,20002423397645)) (right:=powerIntervalFromScaled (85403345895199/10000000000000:ℚ) (20002431477252,20016457687575)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9158032090113/10000000000000:ℚ), (2290829122573/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5952985629/7812500000:ℚ) (9158032090113,9158845745947)) (right:=powerIntervalFromScaled (3815667335969/5000000000000:ℚ) (9162506958457,9163316490292)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14560245343531/10000000000000:ℚ), (1458582372603/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7131666335979/5000000000000:ℚ), (1783556866949/1250000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14263332671958,14268454935592)) (right:=powerIntervalFromScaled (3:ℚ) (14263332671958,14268454935592)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16041970256151/10000000000000:ℚ), (16047731266061/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5347323418717/10000000000000:ℚ), (2674621877677/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895172119687/10000000000000:ℚ), (974487190753/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(541417627397/1000000000000:ℚ), (5439754656469/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(209170877427/2500000000000:ℚ), (841967909887/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-110307693871/1250000000000:ℚ), (-55130895889/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-682528855827/2500000000000:ℚ), (-2726222801711/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1025476464383/10000000000000:ℚ), (-1023908293473/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(979186540019/1000000000000:ℚ), (9792900965849/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨26622896947249, 20000000000000, 1⟩ ⟨26625654065783, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1352297178779/1250000000000:ℚ), (-10815773693663/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-33428010501/10000000000000:ℚ), (-33211241641/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-33428010501/5000000000000:ℚ), (-33211241641/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(5904678981553/1000000000000:ℚ), (29587414399633/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(1843122931079/312500000000:ℚ), (3694275394749/625000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(182284857883713/10000000000000:ℚ), (45716658010019/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21343994895399/10000000000000:ℚ), (21458581334449/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4285264945797/2000000000000:ℚ), (21448001861337/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨42609208220701, 40000000000000, 3⟩ ⟨85403345895199, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-52003482969/5000000000000:ℚ), (4032075683/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(167745456449/10000000000000:ℚ), (170349193019/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(16334935629/2500000000000:ℚ), (66401242621/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(35376088367/10000000000000:ℚ), (11558607/3200000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1525512809247/2500000000000:ℚ), (6104827880313/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4442368155467/5000000000000:ℚ), (4452197167/5000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(428470669109/400000000000:ℚ), (678164627231/625000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9517122280007/10000000000000:ℚ), (1207729052847/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4776249184187/5000000000000:ℚ), (9697953069651/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2931330472561/10000000000000:ℚ), (1479546536129/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(2017615307949/625000000000:ℚ), (2067737065223/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1044576463237/5000000000000:ℚ), (-1038538669597/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8114639696969, 5000000000000, -1⟩ ⟨8124444519717, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1099452106083/10000000000000:ℚ), (-217662883549/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-680285990639/2000000000000:ℚ), (-3363571747343/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(669/320:ℚ), (67/32:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6457025087877/10000000000000:ℚ), (6477574351211/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8114639696969/10000000000000:ℚ) (6457025087877,6461241999526)) (right:=powerIntervalFromScaled (8124444519717/10000000000000:ℚ) (6473371208302,6477574351211)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19371075263631/10000000000000:ℚ), (19432723053633/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5708538251707/2500000000000:ℚ), (-11367323505487/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(5952985629/3906250000:ℚ), (3815667335969/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14983390812907/10000000000000:ℚ), (-14895590344487/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-169895084357/625000000000:ℚ), (-168951461723/625000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨5952985629, 3906250000, -1⟩ ⟨3815667335969, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12280167425339/10000000000000:ℚ), (-487090759791/400000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(627512632281/2500000000000:ℚ), (2525903729661/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1875555480283/10000000000000:ℚ), (1885360303031/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1717639727521/10000000000000:ℚ), (1727615315491/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2121540532081/10000000000000:ℚ), (-2091616099813/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(388509997043/10000000000000:ℚ), (54285953731/1250000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(70003929541/10000000000000:ℚ), (2215343629/312500000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(70003929541/5000000000000:ℚ), (2215343629/156250000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(27401928189971/10000000000000:ℚ), (31018803708273/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8114639696969/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1458582372603/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2290829122573/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (2017615307949/625000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(31018803708273/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8114639696969/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1458582372603/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2290829122573/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(2017615307949/625000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (31018803708273/10000000000000 : ℝ)≤(2017615307949/625000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell30 (p : ℝ) (ha : (99/32 : ℝ)≤p) (hb : p≤(991/320 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(99/32:ℚ), (991/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/991:ℚ), (32/99:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(1/99:ℚ), (31/2973:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(30303030303/1000000000000:ℚ), (312815338043/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8104854661957/10000000000000:ℚ), (811463969697/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(206879405501/312500000000:ℚ), (1655724236813/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6620140976032,6622896947252)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6620140976032,6622896947252)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(7924674399/5000000000000:ℚ), (7976398531/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15849348798,15952797062)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15849348798,15952797062)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(666962750423/78125000000:ℚ), (42778176908247/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85371232054144,85556353816494)) (right:=powerIntervalFromScaled (2:ℚ) (85371232054144,85556353816494)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1304173577377/2500000000000:ℚ), (2619821605123/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8104854661957/10000000000000:ℚ) (5216694309508,5220120876767)) (right:=powerIntervalFromScaled (811463969697/1000000000000:ℚ) (5236223571655,5239643210246)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(831879405501/312500000000:ℚ), (6655724236813/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(7924674399/2500000000000:ℚ), (7976398531/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(4270146537587/500000000000:ℚ), (42794129705309/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3804173577377/2500000000000:ℚ), (7619821605123/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3804173577377/5000000000000:ℚ), (7619821605123/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6859193333063/5000000000000:ℚ), (2744645494633/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (831879405501/312500000000:ℚ) (13718386666126,13722768269203)) (right:=powerIntervalFromScaled (6655724236813/2500000000000:ℚ) (13718845260232,13723227473165)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4997102999587/2500000000000:ℚ), (20016420050521/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4270146537587/500000000000:ℚ) (19988411998348,20002400048903)) (right:=powerIntervalFromScaled (42794129705309/5000000000000:ℚ) (20002408053135,20016420050521)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9154385446193/10000000000000:ℚ), (114495722897/125000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3804173577377/5000000000000:ℚ) (9154385446193,9155201636639)) (right:=powerIntervalFromScaled (7619821605123/10000000000000:ℚ) (9158845745945,9159657831760)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2913077413813/2000000000000:ℚ), (911933949381/625000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14258222579183/10000000000000:ℚ), (14263332671961/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14258222579183,14263332671961)) (right:=powerIntervalFromScaled (3:ℚ) (14258222579183,14263332671961)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16036222934807/10000000000000:ℚ), (3208394051231/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1069081528987/2000000000000:ℚ), (5347323418719/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(779030684347/2000000000000:ℚ), (3897924405297/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(338066050619/625000000000:ℚ), (1086922586187/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(10504277103/125000000000:ℚ), (845614553807/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-882094334227/10000000000000:ℚ), (-220431817573/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-273173589131/1000000000000:ℚ), (-545568748493/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1026191369073/10000000000000:ℚ), (-1024623183521/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4895415079139/5000000000000:ℚ), (76498948439/78125000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨831879405501, 625000000000, 1⟩ ⟨6655724236813, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2163611353853/2000000000000:ℚ), (-10815453341799/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-2075702603/625000000000:ℚ), (-6599175691/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-2075702603/312500000000:ℚ), (-6599175691/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(29587414399627/5000000000000:ℚ), (59303145426897/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(29554203157979/5000000000000:ℚ), (59237153669987/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(36573326407999/2000000000000:ℚ), (183450060271741/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4273170953569/2000000000000:ℚ), (21480534526973/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5361988312869/2500000000000:ℚ), (21469630243289/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨4270146537587, 4000000000000, 3⟩ ⟨42794129705309, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-25943868861/2500000000000:ℚ), (32581275497/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(21008264677/1250000000000:ℚ), (170669544883/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(65464331233/10000000000000:ℚ), (2661027937/400000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17705014333/5000000000000:ℚ), (3615414209/1000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6102075594703/10000000000000:ℚ), (1220969315653/2000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4443954648077/5000000000000:ℚ), (2226886740193/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2142335573271/2000000000000:ℚ), (5425319022381/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4760221064289/5000000000000:ℚ), (4832628396903/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2388963039311/2500000000000:ℚ), (1212676366987/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(731447389319/2500000000000:ℚ), (2953501770909/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8088578320289/2500000000000:ℚ), (331582663277/100000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-262652337333/1250000000000:ℚ), (-2089152926471/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8104854661957, 5000000000000, -1⟩ ⟨811463969697, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-110096362877/1000000000000:ℚ), (-1089847218321/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-426193342231/1250000000000:ℚ), (-10536608849/31250000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(67/32:ℚ), (671/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6436505683433/10000000000000:ℚ), (3228512543941/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8104854661957/10000000000000:ℚ) (6436505683433,6440733479490)) (right:=powerIntervalFromScaled (811463969697/1000000000000:ℚ) (6452810928389,6457025087882)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(19309517050299/10000000000000:ℚ), (9685537631823/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11390311000747/5000000000000:ℚ), (-22681231881979/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3804173577377/2500000000000:ℚ), (7619821605123/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14970808730291/10000000000000:ℚ), (-744152325913/500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2733391385667/10000000000000:ℚ), (-2718321349707/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3804173577377, 2500000000000, -1⟩ ⟨7619821605123, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1531560922573/1250000000000:ℚ), (-12149655132593/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(31512831309/125000000000:ℚ), (2536843661421/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(188536030303/1000000000000:ℚ), (1895145338043/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(107870718243/625000000000:ℚ), (1735888283793/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-265861866141/1250000000000:ℚ), (-524236810223/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(49266446949/1250000000000:ℚ), (439896420529/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(17654373993/2500000000000:ℚ), (35753198681/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(17654373993/1250000000000:ℚ), (35753198681/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(27559182823651/10000000000000:ℚ), (31146418778671/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8104854661957/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(911933949381/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(114495722897/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8088578320289/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(31146418778671/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8104854661957/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (911933949381/625000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (114495722897/125000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(8088578320289/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (31146418778671/10000000000000 : ℝ)≤(8088578320289/2500000000000 : ℝ)).trans h114Lo))
theorem lower300RateCell31 (p : ℝ) (ha : (991/320 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<1 ∧
    (29/10 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(991/320:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (320/991:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (1/3 : ℝ)
  have h16 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(31/2973:ℚ), (1/93:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(156407669021/5000000000000:ℚ), (161290322581/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(4047544677419/5000000000000:ℚ), (4052427330979/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(132347723033/200000000000:ℚ), (1324028195207/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6620140976035)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6620140976035)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(15746571363/10000000000000:ℚ), (15849348801/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,15849348801)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,15849348801)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(85556353816491/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85556353816491,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (85556353816491,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(649227815531/1250000000000:ℚ), (5216694309513/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4047544677419/5000000000000:ℚ) (5193822524248,5197253648836)) (right:=powerIntervalFromScaled (4052427330979/5000000000000:ℚ) (5213269991506,5216694309513)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(532347723033/200000000000:ℚ), (5324028195207/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(15746571363/5000000000000:ℚ), (15849348801/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(85587846959217/10000000000000:ℚ), (85773575700507/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1899227815531/1250000000000:ℚ), (15216694309513/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1899227815531/2500000000000:ℚ), (7608347154757/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13713557464379/10000000000000:ℚ), (13718386666129/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (532347723033/200000000000:ℚ) (13713557464379,13717928230728)) (right:=powerIntervalFromScaled (5324028195207/2000000000000:ℚ) (13714015291722,13718386666129)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3997680602469/2000000000000:ℚ), (20016382670621/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85587846959217/10000000000000:ℚ) (19988403012345,20002376927526)) (right:=powerIntervalFromScaled (85773575700507/10000000000000:ℚ) (20002384857087,20016382670621)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4575377942939/5000000000000:ℚ), (1144502031761/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1899227815531/2500000000000:ℚ) (9150755885878,9151574588667)) (right:=powerIntervalFromScaled (7608347154757/10000000000000:ℚ) (9155201636637,9156016254088)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7285260103397/5000000000000:ℚ), (7298027051921/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14253124614263/10000000000000:ℚ), (7129111289593/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14258222579186)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14258222579186)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16030489253661/10000000000000:ℚ), (16036222934811/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5343496417887/10000000000000:ℚ), (5345407644937/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(3895134718049/10000000000000:ℚ), (3897900058991/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2701972948079/5000000000000:ℚ), (2714739896603/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(105497968239/1250000000000:ℚ), (424622057061/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-440863635147/5000000000000:ℚ), (-176272071821/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-341669317239/1250000000000:ℚ), (-2729462862103/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1026905693271/10000000000000:ℚ), (-1025337493351/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4894897620021/5000000000000:ℚ), (244770753957/250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨532347723033, 400000000000, 1⟩ ⟨5324028195207, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10817735851551/10000000000000:ℚ), (-10815132733393/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-16497939231/5000000000000:ℚ), (-1311276473/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-16497939231/2500000000000:ℚ), (-1311276473/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(11860629085377/2000000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59237153669961/10000000000000:ℚ), (14841544119209/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(9172503013583/500000000000:ℚ), (11502196692387/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21387712797727/10000000000000:ℚ), (2687810735061/1250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21469582052987/10000000000000:ℚ), (167900460199/78125000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨85587846959217, 80000000000000, 3⟩ ⟨85773575700507, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-20709221549/2000000000000:ℚ), (32903827501/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(16838703513/1000000000000:ℚ), (170990153289/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(3279450933/500000000000:ℚ), (3332512643/500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(17721975411/5000000000000:ℚ), (2261726257/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(6102099941009/10000000000000:ℚ), (6104865281951/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4445538524717/5000000000000:ℚ), (8910694395203/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(669474164103/625000000000:ℚ), (2712659919763/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1190469275129/1250000000000:ℚ), (38674693669/40000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4779599075927/5000000000000:ℚ), (4852430518681/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(146013156243/500000000000:ℚ), (736981270621/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3242686935517/1000000000000:ℚ), (16616415409189/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1056637338251/5000000000000:ℚ), (-1050609349331/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨4047544677419, 2500000000000, -1⟩ ⟨4052427330979, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-220486159587/2000000000000:ℚ), (-272833925137/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3417535473599/10000000000000:ℚ), (-1689865123817/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(671/320:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3208008149499/5000000000000:ℚ), (3218252841719/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4047544677419/5000000000000:ℚ) (6416016298998,6420254824895)) (right:=powerIntervalFromScaled (4052427330979/5000000000000:ℚ) (6432280662571,6436505683438)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9624024448497/5000000000000:ℚ), (9654758525157/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-22727052523913/10000000000000:ℚ), (-5656944786157/2500000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1899227815531/1250000000000:ℚ), (7608347154757/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3739521849693/2500000000000:ℚ), (-929397783627/625000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2748433411883/10000000000000:ℚ), (-2733391385663/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1899227815531, 1250000000000, -1⟩ ⟨7608347154757, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-12224696013109/10000000000000:ℚ), (-12121931126149/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(316493904717/1250000000000:ℚ), (1273866171183/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(947572669021/5000000000000:ℚ), (952455322581/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(433550308917/2500000000000:ℚ), (1744139282969/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1066078626941/5000000000000:ℚ), (-525546698441/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(199896991927/5000000000000:ℚ), (222772774301/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(4451928521/625000000000:ℚ), (36060778269/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(4451928521/312500000000:ℚ), (36060778269/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(5543335488653/2000000000000:ℚ), (31274757283581/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4047544677419/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7298027051921/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1144502031761/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3242686935517/1000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(31274757283581/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(4047544677419/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7298027051921/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1144502031761/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (29/10 : ℝ)≤(3242686935517/1000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (31274757283581/10000000000000 : ℝ)≤(3242686935517/1000000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

open scoped BigOperators

private theorem anchorFacts :
    (27331/25000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    scalarEnvelope (3 : ℝ) (841767/1000000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/(3 : ℝ))≤1 := by
  let v0 : ℝ := (3 : ℝ)
  have h0 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := v6 ^ v0
  have h16 : (⟨(6706111737769/10000000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) h6 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(19390962229/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 ^ v0
  have h20 : (⟨(79999999999999/10000000000000:ℚ), (40000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(1491130648213/2500000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 + v4
  have h24 : (⟨(26706111737769/10000000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h4) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v4 * v18
  have h26 : (⟨(19390962229/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 + v20
  have h28 : (⟨(80038781924457/10000000000000:ℚ), (40019390962233/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 + v22
  have h30 : (⟨(3991130648213/2500000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v4
  have h32 : (⟨(3991130648213/5000000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v24 ^ v12
  have h34 : (⟨(1734257442461/1250000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26706111737769/10000000000000:ℚ) (13874059539688,13874059539691)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13874059539689,13874059539692)) h24 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v28 ^ v12
  have h36 : (⟨(10001615652471/5000000000000:ℚ), (10001615652473/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80038781924457/10000000000000:ℚ) (20003231304942,20003231304945)) (right:=powerIntervalFromScaled (40019390962233/5000000000000:ℚ) (20003231304943,20003231304946)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v32 ^ v12
  have h38 : (⟨(72471181841/78125000000:ℚ), (2319077818913/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3991130648213/5000000000000:ℚ) (9276311275648,9276311275651)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9276311275652)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 / v34
  have h40 : (⟨(14417720529247/10000000000000:ℚ), (2883544105851/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h36 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v0 ^ v12
  have h42 : (⟨(14422495703073/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) h0 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 * v10
  have h44 : (⟨(8110490458623/5000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h10) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v0
  have h46 : (⟨(2703496819541/5000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v34
  have h48 : (⟨(974299127017/2500000000000:ℚ), (3897196508071/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 - v40
  have h50 : (⟨(1116455894149/2000000000000:ℚ), (5582279470753/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h40) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v2 - v38
  have h52 : (⟨(180922181087/2500000000000:ℚ), (5653818159/78125000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h38) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v48
  have h54 : (⟨(6102803491929/10000000000000:ℚ), (1525700872983/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v50
  have h56 : (⟨(683278614487/625000000000:ℚ), (5466228915907/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h50 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v14
  have h58 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h14) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v4 * v52
  have h60 : (⟨(180922181087/1250000000000:ℚ), (5653818159/39062500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h52) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v58 / v60
  have h62 : (⟨(10932393629711/10000000000000:ℚ), (10932393629773/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h58 h60 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56Lo : (683278614487/625000000000 : ℝ)≤v56 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.1
  have h62Hi : v62≤(10932393629773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h42Hi : v42≤(3605623925769/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h42.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8753/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using ((by norm_num : (27331/25000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using (h62Hi.trans_lt ((by norm_num : (10932393629773/10000000000000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo))
  · have H := mul_le_mul_of_nonneg_left h42Hi (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))
    exact H.trans (by norm_num)
theorem affine_scalar_bandLower300 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (3 : ℝ) (27331/25000 : ℝ) (29/10 : ℝ) p ∧ affineFrameK (3 : ℝ) (27331/25000 : ℝ) (29/10 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p ∧ affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) p)<cyclicConstant p ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (3 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) x ∧
      normalizedCyclicB x (8753/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) x)<1 ∧
      (29/10 : ℝ)≤scaledCyclicExponentRate x (8753/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (3 : ℝ) x) (3 : ℝ)≤
        scaledCyclicExponentRate x (8753/10000 : ℝ) := by
    intro x hx
    by_cases cut0 : x≤(961/320 : ℝ)
    · exact lower300RateCell0 x hx.1 cut0
    by_cases cut1 : x≤(481/160 : ℝ)
    · exact lower300RateCell1 x (le_of_not_ge cut0) cut1
    by_cases cut2 : x≤(963/320 : ℝ)
    · exact lower300RateCell2 x (le_of_not_ge cut1) cut2
    by_cases cut3 : x≤(241/80 : ℝ)
    · exact lower300RateCell3 x (le_of_not_ge cut2) cut3
    by_cases cut4 : x≤(193/64 : ℝ)
    · exact lower300RateCell4 x (le_of_not_ge cut3) cut4
    by_cases cut5 : x≤(483/160 : ℝ)
    · exact lower300RateCell5 x (le_of_not_ge cut4) cut5
    by_cases cut6 : x≤(967/320 : ℝ)
    · exact lower300RateCell6 x (le_of_not_ge cut5) cut6
    by_cases cut7 : x≤(121/40 : ℝ)
    · exact lower300RateCell7 x (le_of_not_ge cut6) cut7
    by_cases cut8 : x≤(969/320 : ℝ)
    · exact lower300RateCell8 x (le_of_not_ge cut7) cut8
    by_cases cut9 : x≤(97/32 : ℝ)
    · exact lower300RateCell9 x (le_of_not_ge cut8) cut9
    by_cases cut10 : x≤(971/320 : ℝ)
    · exact lower300RateCell10 x (le_of_not_ge cut9) cut10
    by_cases cut11 : x≤(243/80 : ℝ)
    · exact lower300RateCell11 x (le_of_not_ge cut10) cut11
    by_cases cut12 : x≤(973/320 : ℝ)
    · exact lower300RateCell12 x (le_of_not_ge cut11) cut12
    by_cases cut13 : x≤(487/160 : ℝ)
    · exact lower300RateCell13 x (le_of_not_ge cut12) cut13
    by_cases cut14 : x≤(195/64 : ℝ)
    · exact lower300RateCell14 x (le_of_not_ge cut13) cut14
    by_cases cut15 : x≤(61/20 : ℝ)
    · exact lower300RateCell15 x (le_of_not_ge cut14) cut15
    by_cases cut16 : x≤(977/320 : ℝ)
    · exact lower300RateCell16 x (le_of_not_ge cut15) cut16
    by_cases cut17 : x≤(489/160 : ℝ)
    · exact lower300RateCell17 x (le_of_not_ge cut16) cut17
    by_cases cut18 : x≤(979/320 : ℝ)
    · exact lower300RateCell18 x (le_of_not_ge cut17) cut18
    by_cases cut19 : x≤(49/16 : ℝ)
    · exact lower300RateCell19 x (le_of_not_ge cut18) cut19
    by_cases cut20 : x≤(981/320 : ℝ)
    · exact lower300RateCell20 x (le_of_not_ge cut19) cut20
    by_cases cut21 : x≤(491/160 : ℝ)
    · exact lower300RateCell21 x (le_of_not_ge cut20) cut21
    by_cases cut22 : x≤(983/320 : ℝ)
    · exact lower300RateCell22 x (le_of_not_ge cut21) cut22
    by_cases cut23 : x≤(123/40 : ℝ)
    · exact lower300RateCell23 x (le_of_not_ge cut22) cut23
    by_cases cut24 : x≤(197/64 : ℝ)
    · exact lower300RateCell24 x (le_of_not_ge cut23) cut24
    by_cases cut25 : x≤(493/160 : ℝ)
    · exact lower300RateCell25 x (le_of_not_ge cut24) cut25
    by_cases cut26 : x≤(987/320 : ℝ)
    · exact lower300RateCell26 x (le_of_not_ge cut25) cut26
    by_cases cut27 : x≤(247/80 : ℝ)
    · exact lower300RateCell27 x (le_of_not_ge cut26) cut27
    by_cases cut28 : x≤(989/320 : ℝ)
    · exact lower300RateCell28 x (le_of_not_ge cut27) cut28
    by_cases cut29 : x≤(99/32 : ℝ)
    · exact lower300RateCell29 x (le_of_not_ge cut28) cut29
    by_cases cut30 : x≤(991/320 : ℝ)
    · exact lower300RateCell30 x (le_of_not_ge cut29) cut30
    exact lower300RateCell31 x (le_of_not_ge cut30) hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFacts.1 anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(3 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))).trans anchorFacts.2.2


set_option autoImplicit false

theorem frame300_affine_bounds {p : ℝ} (hL : 3≤p) (hU : p≤31/10) :
    1<lower300K p ∧ lower300K p<cyclicConstant p ∧ 0<lower300Q p ∧ lower300Q p<1 ∧
    scalarEnvelope p (lower300Q p)<cyclicConstant p ∧ ((693361/1000000:ℚ):ℝ)*(3:ℝ)^(1/p)≤1 := by
  simpa only [lower300K,lower300Q,affineFrameK,affineScalarQ,Rat.cast_div,Rat.cast_ofNat] using
    affine_scalar_bandLower300 p hL hU




end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
    ∀ p : ℝ, 3 ≤ p → p ≤ 31/10 →
      1 < lower300K p ∧ lower300K p < cyclicConstant p ∧
      0 < lower300Q p ∧ lower300Q p < 1 ∧
      scalarEnvelope p (lower300Q p) < cyclicConstant p ∧
      ((693361/1000000:ℚ):ℝ) * (3:ℝ)^(1/p) ≤ 1 := fun _ lo hi ↦ HlawkaSchatten.MiddlePrimal.frame300_affine_bounds lo hi

#print axioms solution
