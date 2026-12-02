-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_8_9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:33.314961+00:00
-- url     : https://prove2.me/submissions/5ba8476a-8f6e-4aa4-a9c7-24d569c54211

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
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order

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

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]



/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]




/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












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

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private noncomputable def pairLength (q x y : ℝ) : ℝ := lpNorm q ![x,y]

private theorem pairLength_nonneg (q x y : ℝ) : 0≤pairLength q x y := lpNorm_nonneg q _

private theorem pairLength_power {q : ℝ} (hq : 0<q) (x y : ℝ) :
    (pairLength q x y)^q=|x|^q+|y|^q := by
  simpa [pairLength,Fin.sum_univ_two,Real.norm_eq_abs] using lpNorm_rpow hq (![x,y] : Fin 2 → ℝ)

private theorem root_power {q m : ℝ} (hq : 0<q) (hm : 0≤m) : (m^(1/q))^q=m := by
  rw [←Real.rpow_mul hm,one_div_mul_cancel hq.ne',Real.rpow_one]

private theorem pairLength_blend {q t : ℝ} (hq : 1≤q) (ht₀ : 0≤t) (ht₁ : t≤1)
    (x₀ x₁ y₀ y₁ : ℝ) :
    pairLength q ((1-t)*x₀+t*x₁) ((1-t)*y₀+t*y₁)≤
      (1-t)*pairLength q x₀ y₀+t*pairLength q x₁ y₁ := by
  have V : (1-t) • (![x₀,y₀] : Fin 2 → ℝ)+t • ![x₁,y₁]=
      ![(1-t)*x₀+t*x₁,(1-t)*y₀+t*y₁] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hq).2
    (Set.mem_univ ![x₀,y₀]) (Set.mem_univ ![x₁,y₁]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [V] at H
  exact H

private theorem pairLength_left_shift {q A c x y : ℝ} (hq : 1≤q) (hA₀ : 0≤A) (hA₁ : A≤1) :
    pairLength q (A*x) c≤pairLength q (A*y) c+|x-y| := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have V : (![A*y,c] : Fin 2 → ℝ)+![A*(x-y),0]=![A*x,c] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  have H := lpNorm_add hq (![A*y,c] : Fin 2 → ℝ) ![A*(x-y),0]
  rw [V] at H
  have oneCoord : pairLength q (A*(x-y)) 0=|A*(x-y)| := by
    apply (Real.rpow_left_inj (pairLength_nonneg _ _ _) (abs_nonneg _) hq₀.ne').mp
    rw [pairLength_power hq₀,abs_zero,Real.zero_rpow hq₀.ne',add_zero]
  change pairLength q (A*x) c≤pairLength q (A*y) c+pairLength q (A*(x-y)) 0 at H
  rw [oneCoord,abs_mul,abs_of_nonneg hA₀] at H
  exact H.trans (add_le_add (le_refl _) (mul_le_of_le_one_left (abs_nonneg _) hA₁))

private theorem endpoint_same_sign_blend {l u z c t : ℝ}
    (hlz : l≤z) (hzu : z≤u) (hz : (1-t)*l+t*u=z)
    (hl : |l-c| < |l|) (hu : |u-c| < |u|) :
    (1-t)*|l|+t*|u|=|z| := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (h.trans (hlz.trans hzu)),abs_of_nonneg (h.trans hlz)]
    exact hz
  · have hc : c<0 := by
      have H := (abs_lt.mp hl).1
      rw [abs_of_neg h] at H
      linarith only [H]
    have hu' : u<0 := by
      by_contra! ht
      have H := (abs_lt.mp hu).2
      rw [abs_of_nonneg ht] at H
      linarith only [hc,H]
    rw [abs_of_neg h,abs_of_neg hu',abs_of_neg (hzu.trans_lt hu')]
    linarith only [hz]

/-- The scalar directional error reaches its largest value at an endpoint. -/
theorem abs_power_minus_scaled_power_le_of_endpoints {q c n M l z u : ℝ}
    (hq : 1≤q) (hn : n≤1) (hlz : l≤z) (hzu : z≤u)
    (hl : |l-c|^q-n*|l|^q≤M) (hu : |u-c|^q-n*|u|^q≤M) :
    |z-c|^q-n*|z|^q≤M := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le (hlz.trans hzu) with he | he
  · have hz : z=l := le_antisymm (by simpa only [←he] using hzu) hlz
    simpa only [hz] using hl
  let t := (z-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr he.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right hzu _)
  have hz : (1-t)*l+t*u=z := by dsimp [t]; field_simp [sub_ne_zero.mpr he.ne'] <;> ring
  have hzc : (1-t)*(l-c)+t*(u-c)=z-c := by linarith only [hz]
  rcases lt_or_ge n 0 with hn' | hn'
  · let A := (-n)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) (A*x)
    have hA : 0≤A := Real.rpow_nonneg (neg_nonneg.mpr hn'.le) _
    have hPower (x : ℝ) : (f x)^q=|x-c|^q-n*|x|^q := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,Real.mul_rpow hA (abs_nonneg x),
        root_power hq₀ (neg_nonneg.mpr hn'.le)]
      ring
    have hM : 0≤M := by
      have H : 0≤(f l)^q := Real.rpow_nonneg (pairLength_nonneg q _ _) q
      rw [hPower] at H
      exact H.trans hl
    have bound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤M^(1/q) := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg q _ _) (Real.rpow_nonneg hM _) hq₀).mp
      rw [hPower,root_power hq₀ hM]
      exact hx
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) (A*l) (A*u)
    rw [hzc,show (1-t)*(A*l)+t*(A*u)=A*z by rw [←hz]; ring] at blend
    have hz' : f z≤M^(1/q) := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (bound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (bound u hu) ht₀)
      change f z≤(1-t)*f l+t*f u at blend
      linarith only [H,blend]
    have H := Real.rpow_le_rpow (pairLength_nonneg q _ _) hz' hq₀.le
    rwa [hPower,root_power hq₀ hM] at H
  let A := n^(1/q)
  have hA : 0≤A := Real.rpow_nonneg hn' _
  have hA₁ : A≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hn' hn (one_div_nonneg.mpr hq₀.le)
  have scale (x : ℝ) : (A*|x|)^q=n*|x|^q := by
    rw [Real.mul_rpow hA (abs_nonneg x),root_power hq₀ hn']
  rcases le_or_gt 0 M with hM | hM
  · let B := M^(1/q)
    let R (x : ℝ) := pairLength q (A*x) B
    have hB : 0≤B := Real.rpow_nonneg hM _
    have hPow (x : ℝ) : (R x)^q=n*|x|^q+M := by
      dsimp [R]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB,scale,root_power hq₀ hM]
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c|≤R x := by
      apply (Real.rpow_le_rpow_iff (abs_nonneg _) (pairLength_nonneg q _ _) hq₀).mp
      rw [hPow]
      linarith only [hx]
    have hlo := hBound l hl
    have hhi := hBound u hu
    have hZ : |z-c|≤R z := by
      rcases le_or_gt z c with h | h
      · have H := pairLength_left_shift (c:=B) (x:=l) (y:=z) hq hA hA₁
        change R l≤R z+|l-z| at H
        rw [abs_of_nonpos (sub_nonpos.mpr hlz)] at H
        rw [abs_of_nonpos (sub_nonpos.mpr (hlz.trans h))] at hlo
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [H,hlo]
      · have H := pairLength_left_shift (c:=B) (x:=u) (y:=z) hq hA hA₁
        change R u≤R z+|u-z| at H
        rw [abs_of_nonneg (sub_nonneg.mpr hzu)] at H
        rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hzu))] at hhi
        rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
        linarith only [H,hhi]
    have H := Real.rpow_le_rpow (abs_nonneg _) hZ hq₀.le
    rw [hPow] at H
    linarith only [H]
  · let B := (-M)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) B
    have hB : 0≤B := Real.rpow_nonneg (neg_nonneg.mpr hM.le) _
    have hPow (x : ℝ) : (f x)^q=|x-c|^q-M := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_of_nonneg hB,root_power hq₀ (neg_nonneg.mpr hM.le)]
      ring
    have hStrict (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c| < |x| := by
      apply (Real.rpow_lt_rpow_iff (abs_nonneg _) (abs_nonneg _) hq₀).mp
      have H := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (abs_nonneg x) q)
      linarith only [hx,hM,H]
    have hSign := endpoint_same_sign_blend hlz hzu hz (hStrict l hl) (hStrict u hu)
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤A*|x| := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg _ _ _) (mul_nonneg hA (abs_nonneg _)) hq₀).mp
      rw [hPow,scale]
      linarith only [hx]
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) B B
    rw [hzc,show (1-t)*B+t*B=B by ring] at blend
    change f z≤(1-t)*f l+t*f u at blend
    have hz' : f z≤A*|z| := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (hBound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (hBound u hu) ht₀)
      have eq : (1-t)*(A*|l|)+t*(A*|u|)=A*|z| := by rw [←hSign]; ring
      rw [eq] at H
      exact blend.trans H
    have H := Real.rpow_le_rpow (pairLength_nonneg _ _ _) hz' hq₀.le
    rw [hPow,scale] at H
    linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem signedNormPower_mul (p a b : ℝ) :
    signedNormPower p (a*b)=signedNormPower p a*signedNormPower p b := by
  simp only [signedNormPower,abs_mul,Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]

private theorem signedNormPower_abs_power {p q : ℝ} (hp : 2<p) (_hq : 0<q)
    (hConj : (p-1)*q=p) (x : ℝ) : |signedNormPower p x|^q=|x|^p := by
  rw [abs_signedNormPower hp,←Real.rpow_mul (abs_nonneg x),hConj]

theorem signedNormPower_mono {p : ℝ} (hp : 2≤p) : Monotone (signedNormPower p) := by
  intro x y hxy
  have ep : 0≤p-2 := sub_nonneg.mpr hp
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp only [signedNormPower,abs_of_nonneg hx,abs_of_nonneg hy]
    exact mul_le_mul (Real.rpow_le_rpow hx hxy ep) hxy hx (Real.rpow_nonneg hy _)
  by_cases hy : y≤0
  · have hx' : x≤0 := hxy.trans hy
    have H := mul_le_mul (Real.rpow_le_rpow (neg_nonneg.mpr hy) (neg_le_neg hxy) ep)
      (neg_le_neg hxy) (neg_nonneg.mpr hy) (Real.rpow_nonneg (neg_nonneg.mpr hx') (p-2))
    simp only [signedNormPower,abs_of_nonpos hx',abs_of_nonpos hy]
    linarith only [H]
  · have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    unfold signedNormPower
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx').trans
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy')

def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p

private theorem SmallRowMomentBound.scale {p q k wy wz ww u v w : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (h : SmallRowMomentBound p q k wy wz ww u v w) (t : ℝ) :
    SmallRowMomentBound p q k wy wz ww (t*u) (t*v) (t*w) := by
  unfold SmallRowMomentBound at h ⊢
  have factor : signedNormPower p (t*w)-k*(signedNormPower p (t*u)+signedNormPower p (t*v))=
      signedNormPower p t*(signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)) := by
    simp only [signedNormPower_mul]
    ring
  rw [factor,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),signedNormPower_abs_power hp hq hConj]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg t) p)
  nlinarith only [H]

/-- Homogeneous scalar inequality recovered from the two signed unit-coordinate charts. -/
theorem small_row_moment_of_unit_rays {p q k wy wz ww a b : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (first : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww 1 t (a+b*t))
    (second : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww t 1 (a*t+b))
    (u v : ℝ) : SmallRowMomentBound p q k wy wz ww u v (a*u+b*v) := by
  by_cases firstDom : |v|≤|u|
  · by_cases h0 : u=0
    · have h' : v=0 := abs_eq_zero.mp
        (le_antisymm (by simpa only [h0,abs_zero] using firstDom) (abs_nonneg _))
      subst u
      subst v
      simp [SmallRowMomentBound,signedNormPower,Real.zero_rpow hq.ne',
        Real.zero_rpow (by linarith only [hp] : p≠0)]
    let t := v/u
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr firstDom
    have hm : u*t=v := by dsimp [t]; field_simp [h0]
    have wEq : u*(a+b*t)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (first t ht).scale hp hq hConj u
  · have hdom := le_of_not_ge firstDom
    have h0 : v≠0 := by
      intro hv
      rw [hv,abs_zero] at firstDom
      exact firstDom (abs_nonneg u)
    let t := u/v
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr hdom
    have hm : v*t=u := by dsimp [t]; field_simp [h0]
    have wEq : v*(a*t+b)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (second t ht).scale hp hq hConj v

/-- Transfer the two extreme third-coordinate bounds to any intermediate value. -/
theorem small_row_moment_of_bracket {p q k wy wz ww u v w l r : ℝ}
    (hp : 2<p) (hq : 1≤q) (hConj : (p-1)*q=p) (hw : ww≤1)
    (hLo : l≤w) (hHi : w≤r)
    (hl : SmallRowMomentBound p q k wy wz ww u v l)
    (hr : SmallRowMomentBound p q k wy wz ww u v r) :
    SmallRowMomentBound p q k wy wz ww u v w := by
  let c := k*(signedNormPower p u+signedNormPower p v)
  let M := wy*|u|^p+wz*|v|^p
  have hq₀ := zero_lt_one.trans_le hq
  have endpoint (x : ℝ) (hx : SmallRowMomentBound p q k wy wz ww u v x) :
      |signedNormPower p x-c|^q-ww*|signedNormPower p x|^q≤M := by
    rw [signedNormPower_abs_power hp hq₀ hConj]
    unfold SmallRowMomentBound at hx
    dsimp only [c,M]
    linarith only [hx]
  have hm := signedNormPower_mono hp.le
  have H := abs_power_minus_scaled_power_le_of_endpoints hq hw (hm hLo) (hm hHi)
    (endpoint l hl) (endpoint r hr)
  rw [signedNormPower_abs_power hp hq₀ hConj] at H
  unfold SmallRowMomentBound
  dsimp only [c,M] at H
  linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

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

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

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

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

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

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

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

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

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

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩


def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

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


theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩






end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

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

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩



def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))


def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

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

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000


structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2




















end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩



end HlawkaSchatten.Threshold
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2000000

def signedPowerInterval (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  ⟨if 0≤I.lo then w.lower.values.lo else -w.lower.values.hi,
    if 0≤I.hi then w.upper.values.hi else -w.upper.values.lo⟩

def SignedPowerValid (w : PowerRangeWitness) (I E : RatInterval) : Prop :=
  w.lower.Valid |I.lo| E.lo E.hi ∧ w.upper.Valid |I.hi| E.lo E.hi

instance (w : PowerRangeWitness) (I E : RatInterval) : Decidable (SignedPowerValid w I E) := by
  unfold SignedPowerValid
  infer_instance

theorem signedPowerInterval_sound {w : PowerRangeWitness} {I E : RatInterval} {p x : ℝ}
    (hp : 2<p) (hE : 0<E.lo) (he : E.Contains (p-1)) (hx : I.Contains x)
    (hv : SignedPowerValid w I E) : (signedPowerInterval w I).Contains (signedNormPower p x) := by
  have hMon := signedNormPower_mono hp.le
  obtain ⟨hLo,hHi⟩ := hv
  have a := PowerIntervalCertificate.sound hLo hE he.1 he.2
  have b := PowerIntervalCertificate.sound hHi hE he.1 he.2
  constructor
  · refine le_trans ?_ (hMon hx.1)
    by_cases sign : 0≤I.lo
    · have h : 0≤(I.lo:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using a.1
    · have h : (I.lo:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have A := neg_le_neg a.2
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using A
  · refine le_trans (hMon hx.2) ?_
    by_cases sign : 0≤I.hi
    · have h : 0≤(I.hi:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using b.2
    · have h : (I.hi:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have B := neg_le_neg b.1
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using B

structure SmallRowRayCell where
  p : RatInterval
  t : RatInterval
  a : ℚ
  b : ℚ
  wy : ℚ
  wz : ℚ
  ww : ℚ
  second : Bool


def SmallRowRayCell.slope (c : SmallRowRayCell) : RatInterval := c.p.sub (RatInterval.point 1)
def SmallRowRayCell.dual (c : SmallRowRayCell) : RatInterval := (RatInterval.point 1).add c.slope.reciprocal
def SmallRowRayCell.total (c : SmallRowRayCell) : RatInterval :=
  if c.second then (c.t.scale c.a).add (RatInterval.point c.b)
  else (RatInterval.point c.a).add (c.t.scale c.b)







end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)

theorem NormRatioTriangle.projected_endpoints {P : NormRatioTriangle} {a b : ℝ}
    (h : P.Contains a b) (u v : ℝ) :
    ∃ lo hi : Fin 3, (P.a lo:ℝ)*u+P.b lo*v≤a*u+b*v ∧ a*u+b*v≤(P.a hi:ℝ)*u+P.b hi*v := by
  obtain ⟨w,hw,hs,ha,hb⟩ := h
  let f (i : Fin 3) : ℝ := (P.a i:ℝ)*u+P.b i*v
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hSum : a*u+b*v=∑ i,w i*f i := by
    rw [ha,hb,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    ring
  refine ⟨lo,hi,?_,?_⟩
  · change f lo≤a*u+b*v
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H
  · change a*u+b*v≤f hi
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hhi i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H

structure SmallRowTriangleParameters where
  exponents : RatInterval
  triangle : NormRatioTriangle
  wy : ℚ
  wz : ℚ
  ww : ℚ

def SmallRowTriangleParameters.cell (D : SmallRowTriangleParameters) (I : RatInterval) (second : Bool)
    (i : Fin 3) : SmallRowRayCell :=
  ⟨D.exponents,I,D.triangle.a i,D.triangle.b i,D.wy,D.wz,D.ww,second⟩

def smallRowRayHalf (I : RatInterval) (right : Bool) : RatInterval :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩






def smallRowRayRoot : RatInterval := ⟨-1,1⟩



end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2700000

structure SmallRowFastWitness where
  totalSigned : PowerRangeWitness
  errorPower : PowerRangeWitness

def unsignedPowerFromSigned (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  (signedPowerInterval w I).absolute.mul I.absolute

private theorem unsignedPowerFromSigned_sound {I : RatInterval} {w : PowerRangeWitness}
    {p x : ℝ} (hp : 2<p) (hx : I.Contains x)
    (hSigned : (signedPowerInterval w I).Contains (signedNormPower p x)) :
    (unsignedPowerFromSigned w I).Contains (|x|^p) := by
  have H := RatInterval.contains_mul (RatInterval.contains_absolute hSigned) (RatInterval.contains_absolute hx)
  rw [abs_signedNormPower hp] at H
  have power : |x|^(p-1)*|x|=|x|^p := by
    by_cases h : x=0
    · simp [h,Real.zero_rpow (show p≠0 by linarith only [hp])]
    · rw [←Real.rpow_add_one (abs_ne_zero.mpr h)]
      congr 1
      ring
  rwa [power] at H

def SmallRowRayCell.fastError (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  (signedPowerInterval w.totalSigned c.total).sub
    (((RatInterval.point 1).add (signedPowerInterval line c.t)).scale (112769/100000))

def SmallRowRayCell.fastBudget (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  ((RatInterval.point fixed).add ((unsignedPowerFromSigned line c.t).scale varying)).add
    ((unsignedPowerFromSigned w.totalSigned c.total).scale c.ww)

def SmallRowRayCell.FastValid (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : Prop :=
  2<c.p.lo ∧ 0<c.slope.lo ∧ 0<c.dual.lo ∧ SignedPowerValid w.totalSigned c.total c.slope ∧
  w.errorPower.Valid (c.fastError line w).absolute c.dual ∧ w.errorPower.result.hi≤(c.fastBudget line w).lo

instance (c : SmallRowRayCell) (line : PowerRangeWitness) (w : SmallRowFastWitness) :
    Decidable (c.FastValid line w) := by
  unfold SmallRowRayCell.FastValid
  infer_instance

theorem SmallRowRayCell.fastSound {c : SmallRowRayCell} {line : PowerRangeWitness}
    {w : SmallRowFastWitness} {p t : ℝ}
    (valid : c.FastValid line w) (lineValid : SignedPowerValid line c.t c.slope)
    (hp : c.p.Contains p) (ht : c.t.Contains t) :
    if c.second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww t 1 (c.a*t+c.b)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww 1 t (c.a+c.b*t) := by
  obtain ⟨hP,hS,hQ,hTotalSigned,hErrorPower,check⟩ := valid
  let z := if c.second then (c.a:ℝ)*t+c.b else (c.a:ℝ)+c.b*t
  have hz : c.total.Contains z := by
    by_cases h : c.second
    · simpa only [SmallRowRayCell.total,z,if_pos h] using
        (RatInterval.contains_add (RatInterval.contains_scale ht c.a) (RatInterval.point_contains c.b))
    · simpa only [SmallRowRayCell.total,z,if_neg h] using
        (RatInterval.contains_add (RatInterval.point_contains c.a) (RatInterval.contains_scale ht c.b))
  have hp' : 2<p := (show (2:ℝ)<c.p.lo by exact_mod_cast hP).trans_le hp.1
  have hS' : c.slope.Contains (p-1) := by
    simpa only [SmallRowRayCell.slope,Rat.cast_one] using
      (RatInterval.contains_sub hp (RatInterval.point_contains (1:ℚ)))
  have hQ' : c.dual.Contains (1+1/(p-1)) := by
    simpa only [SmallRowRayCell.dual,Rat.cast_one] using
      (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) (RatInterval.contains_reciprocal hS' hS))
  have hT := signedPowerInterval_sound hp' hS hS' ht lineValid
  have hZ := signedPowerInterval_sound hp' hS hS' hz hTotalSigned
  have hError := RatInterval.contains_sub hZ
    (RatInterval.contains_scale (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) hT) (112769/100000))
  change (c.fastError line w).Contains _ at hError
  have hF := PowerRangeWitness.sound hErrorPower hQ (RatInterval.contains_absolute hError) hQ'
  have htPow := unsignedPowerFromSigned_sound hp' ht hT
  have hzPow := unsignedPowerFromSigned_sound hp' hz hZ
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  have hBudget := RatInterval.contains_add
    (RatInterval.contains_add (RatInterval.point_contains fixed) (RatInterval.contains_scale htPow varying))
    (RatInterval.contains_scale hzPow c.ww)
  change (c.fastBudget line w).Contains _ at hBudget
  have hCheck : (w.errorPower.result.hi:ℝ)≤(c.fastBudget line w).lo := by exact_mod_cast check
  have H := hF.2.trans (hCheck.trans hBudget.1)
  have hOne : signedNormPower p 1=1 := by rw [signedNormPower_of_nonneg hp' (by norm_num),Real.one_rpow]
  by_cases h : c.second <;>
    simp [SmallRowMomentBound,z,h,fixed,varying,hOne,add_comm] at H ⊢ <;> exact H

inductive SmallRowFastTree where
  | leaf (line : PowerRangeWitness) (witnesses : Fin 3 → SmallRowFastWitness)
  | split (left right : SmallRowFastTree)

def SmallRowFastTree.check (D : SmallRowTriangleParameters) (second : Bool) :
    SmallRowFastTree → RatInterval → Bool
  | .leaf line data,I => decide
      (SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ i : Fin 3,(D.cell I second i).FastValid line (data i))
  | .split left right,I =>
      left.check D second (smallRowRayHalf I false) && right.check D second (smallRowRayHalf I true)

theorem SmallRowFastTree.check_split {D : SmallRowTriangleParameters} {second : Bool} {I : RatInterval}
    {left right : SmallRowFastTree}
    (hL : left.check D second (smallRowRayHalf I false)=true)
    (hR : right.check D second (smallRowRayHalf I true)=true) :
    (SmallRowFastTree.split left right).check D second I=true :=
  Bool.and_eq_true_iff.mpr ⟨hL,hR⟩

private theorem small_row_ray_half_covers {I : RatInterval} {t : ℝ} (h : I.Contains t) :
    (smallRowRayHalf I false).Contains t ∨ (smallRowRayHalf I true).Contains t := by
  rcases le_or_gt t (((I.lo+I.hi)/2:ℚ):ℝ) with hM | hM
  · exact Or.inl ⟨h.1,hM⟩
  · exact Or.inr ⟨hM.le,h.2⟩

theorem SmallRowFastTree.sound (D : SmallRowTriangleParameters) (second : Bool) (tree : SmallRowFastTree)
    {I : RatInterval} {p t : ℝ} (checked : tree.check D second I=true)
    (hp : D.exponents.Contains p) (ht : I.Contains t) (i : Fin 3) :
    if second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww t 1 (D.triangle.a i*t+D.triangle.b i)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww 1 t (D.triangle.a i+D.triangle.b i*t) := by
  induction tree generalizing I with
  | leaf line data =>
    have H : SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ j : Fin 3,(D.cell I second j).FastValid line (data j) := of_decide_eq_true checked
    exact SmallRowRayCell.fastSound (H.2 i) H.1 hp ht
  | split left right ihL ihR =>
    have h := Bool.and_eq_true_iff.mp checked
    rcases small_row_ray_half_covers ht with L | R
    · exact ihL h.1 L
    · exact ihR h.2 R

theorem small_row_triangle_of_fast_trees {D : SmallRowTriangleParameters} (first second : SmallRowFastTree)
    (firstChecked : first.check D false smallRowRayRoot=true)
    (secondChecked : second.check D true smallRowRayRoot=true) (hw : D.ww≤1)
    {p a b : ℝ} (hp : D.exponents.Contains p) (hp' : 2<p) (hAB : D.triangle.Contains a b) (u v : ℝ) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww u v (a*u+b*v) := by
  have hp₁ : 0<p-1 := by linarith only [hp']
  have qOne : (1:ℝ)≤1+1/(p-1) := le_add_of_nonneg_right (one_div_nonneg.mpr hp₁.le)
  have hConj : (p-1)*(1+1/(p-1))=p := by
    field_simp [show p-1≠0 by linarith only [hp']]
    ring
  have bound (i : Fin 3) : SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      D.wy D.wz D.ww u v ((D.triangle.a i:ℝ)*u+D.triangle.b i*v) := by
    apply small_row_moment_of_unit_rays hp' (zero_lt_one.trans_le qOne) hConj
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact first.sound D false firstChecked hp ht' i
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact second.sound D true secondChecked hp ht' i
  obtain ⟨lo,hi,low,high⟩ := NormRatioTriangle.projected_endpoints hAB u v
  exact small_row_moment_of_bracket hp' qOne hConj (by exact_mod_cast hw) low high (bound lo) (bound hi)


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6301006273129/8000000000000:ℚ),(3475614273129/8000000000000:ℚ),(5661/31250:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (18788821/214145600:ℚ) (48482713419,49676960343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (548590945276601391/1000000000000000000:ℚ) (4165219733535,4170461198661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (229040667366510057/500000000000000000:ℚ) (3201928847373,3207169135079), powerIntervalFromScaled (880076339354802759/1000000000000000000:ℚ) (8299863735524,8302084885571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (203457923497060057/500000000000000000:ℚ) (2693880178117,2698958477519), powerIntervalFromScaled (868954268947402759/1000000000000000000:ℚ) (8147302799618,8149700222150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/214145600:ℚ) (48482713419,49676960343), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (212852270006660057/500000000000000000:ℚ) (2877229246324,2882380645140), powerIntervalFromScaled (875706852190502759/1000000000000000000:ℚ) (8239821557508,8242112565805)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (2071358941/6424368000:ℚ) (838398798581,847942489351)⟩,⟨powerIntervalFromScaled (99255239449124271/125000000000000000:ℚ) (7143319033738,7146770466962), powerIntervalFromScaled (211665632952789257/250000000000000000:ℚ) (7844223276902,7846958652164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (813059521/2141456000:ℚ) (1199264211632,1210934748858)⟩,⟨powerIntervalFromScaled (94717836205286771/125000000000000000:ℚ) (6672007184259,6675885171717), powerIntervalFromScaled (203626631555614257/250000000000000000:ℚ) (7413452636553,7416639277255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (838398798581,847942489351), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251)⟩,⟨powerIntervalFromScaled (403497597785649461/500000000000000000:ℚ) (7313936763197,7317222622744), powerIntervalFromScaled (429688801268215701/500000000000000000:ℚ) (8016655464715,8019200586170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (813059521/2141456000:ℚ) (1199264211632,1210934748858), powerIntervalFromScaled (882523/2141456:ℚ) (1435115849962,1447894079299)⟩,⟨powerIntervalFromScaled (383353772833249461/500000000000000000:ℚ) (6787464930169,6791242716515), powerIntervalFromScaled (411645530615665701/500000000000000000:ℚ) (7530371945866,7533439569816)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251), powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479)⟩,⟨powerIntervalFromScaled (163046191312347449/200000000000000000:ℚ) (7423072785040,7426249732317), powerIntervalFromScaled (54214299857754901/62500000000000000:ℚ) (8126447490772,8128868693377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (150161945902407449/200000000000000000:ℚ) (6583146380241,6587099536879), powerIntervalFromScaled (50471601862623651/62500000000000000:ℚ) (7321214967459,7324493636041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/2141456:ℚ) (1435115849962,1447894079299), powerIntervalFromScaled (951986479/2141456000:ℚ) (1694136338882,1707926361532)⟩,⟨powerIntervalFromScaled (154178706131287449/200000000000000000:ℚ) (6841588833963,6845318675388), powerIntervalFromScaled (51708867963898651/62500000000000000:ℚ) (7584480590682,7587492251448)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1370360949703,1382854117414)⟩,⟨powerIntervalFromScaled (207787229050721751/250000000000000000:ℚ) (7635443633306,7638402077866), powerIntervalFromScaled (858500985537456399/1000000000000000000:ℚ) (8004729649793,8007288102214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134)⟩,⟨powerIntervalFromScaled (191165830332721751/250000000000000000:ℚ) (6761082715387,6764883647897), powerIntervalFromScaled (794330501654856399/1000000000000000000:ℚ) (7147106412980,7150554233727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (951986479/2141456000:ℚ) (1694136338882,1707926361532), powerIntervalFromScaled (1973436437/4282912000:ℚ) (1832440751190,1846694694450)⟩,⟨powerIntervalFromScaled (196191214624821751/250000000000000000:ℚ) (7021904779092,7025470484779), powerIntervalFromScaled (814348725793056399/1000000000000000000:ℚ) (7411357629657,7414546378950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1370360949703,1382854117414), powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995)⟩,⟨powerIntervalFromScaled (415856383011395613/500000000000000000:ℚ) (7643000766312,7645951278005), powerIntervalFromScaled (26844844392956779/31250000000000000:ℚ) (8011994191127,8014544526099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (381603772237395613/500000000000000000:ℚ) (6742314555954,6746131864644), powerIntervalFromScaled (24774510348256779/31250000000000000:ℚ) (7126821973077,7130289107902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/4282912000:ℚ) (1832440751190,1846694694450), powerIntervalFromScaled (510724979/1070728000:ℚ) (1976661881779,1991348668234)⟩,⟨powerIntervalFromScaled (391634091899445613/500000000000000000:ℚ) (7002378326327,7005962130112), powerIntervalFromScaled (1587552813331869/1953125000000000:ℚ) (7391164826629,7394373856064)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1623206923548,1636739204609)⟩,⟨powerIntervalFromScaled (166219977354618207/200000000000000000:ℚ) (7634786615673,7637745749410), powerIntervalFromScaled (214599155586230681/250000000000000000:ℚ) (8003310227101,8005870264492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127)⟩,⟨powerIntervalFromScaled (152124176804258207/200000000000000000:ℚ) (6709007329246,6712853515526), powerIntervalFromScaled (197527421503680681/250000000000000000:ℚ) (7091775747021,7095276056240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/1070728000:ℚ) (1976661881779,1991348668234), powerIntervalFromScaled (422472679/856582400:ℚ) (2126838754734,2141925052592)⟩,⟨powerIntervalFromScaled (156116260394958207/200000000000000000:ℚ) (6967366703773,6970982762347), powerIntervalFromScaled (202529547398280681/250000000000000000:ℚ) (7355261211881,7358506104640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1623206923548,1636739204609), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515)⟩,⟨powerIntervalFromScaled (829310693248919711/1000000000000000000:ℚ) (7610822740435,7613806955542), powerIntervalFromScaled (856586251113457037/1000000000000000000:ℚ) (7978700334973,7981287795034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (756904805782919711/1000000000000000000:ℚ) (6661248008027,6665135187693), powerIntervalFromScaled (786308191456957037/1000000000000000000:ℚ) (7042057858892,7045604804008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (422472679/856582400:ℚ) (2126838754734,2141925052592), powerIntervalFromScaled (1090913437/2141456000:ℚ) (2283009333363,2298459605559)⟩,⟨powerIntervalFromScaled (776705015944519711/1000000000000000000:ℚ) (6916953813909,6920615872148), powerIntervalFromScaled (806223067994857037/1000000000000000000:ℚ) (7303731020619,7307026946078)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645)⟩,⟨powerIntervalFromScaled (811602632414933409/1000000000000000000:ℚ) (7374929485434,7378154763051), powerIntervalFromScaled (863560939947416351/1000000000000000000:ℚ) (8073643921518,8076124989213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (735487629187233409/1000000000000000000:ℚ) (6388095715114,6392207801573), powerIntervalFromScaled (791337989773016351/1000000000000000000:ℚ) (7107863626201,7111348737575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/2141456000:ℚ) (2283009333363,2298459605559), powerIntervalFromScaled (290094229/535364000:ℚ) (2613478525592,2629541544542)⟩,⟨powerIntervalFromScaled (754784935025233409/1000000000000000000:ℚ) (6634051374772,6637961678893), powerIntervalFromScaled (811099115470216351/1000000000000000000:ℚ) (7368256236381,7371488177664)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771)⟩,⟨powerIntervalFromScaled (400479420530920491/500000000000000000:ℚ) (7234269685299,7237633575480), powerIntervalFromScaled (852943948619227123/1000000000000000000:ℚ) (7929259748727,7931901970748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866)⟩,⟨powerIntervalFromScaled (360666886926170491/500000000000000000:ℚ) (6209564749971,6213814821177), powerIntervalFromScaled (776974102063427123/1000000000000000000:ℚ) (6920449683252,6924108568620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (290094229/535364000:ℚ) (2613478525592,2629541544542), powerIntervalFromScaled (245968079/428291200:ℚ) (2968354186115,2984862460319)⟩,⟨powerIntervalFromScaled (369940430903520491/500000000000000000:ℚ) (6443832871516,6447900403377), powerIntervalFromScaled (796244672762927123/1000000000000000000:ℚ) (7172243807319,7175667578626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771), powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806)⟩,⟨powerIntervalFromScaled (49100879452957877/62500000000000000:ℚ) (7032991682777,7036547077880), powerIntervalFromScaled (837682613078085881/1000000000000000000:ℚ) (7723157096722,7726022809114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (43917805121514127/62500000000000000:ℚ) (5976780572350,5981199463501), powerIntervalFromScaled (758162913769585881/1000000000000000000:ℚ) (6677405292539,6681278658691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (245968079/428291200:ℚ) (2968354186115,2984862460319), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (45014370032064127/62500000000000000:ℚ) (6195708222871,6199968698337), powerIntervalFromScaled (776694619726585881/1000000000000000000:ℚ) (6916818761159,6920480941921)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (442818473806531759/1000000000000000000:ℚ) (3047501695478,3052705917762), powerIntervalFromScaled (429112366546662769/500000000000000000:ℚ) (8000972568686,8003535215588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (387679755506512769/500000000000000000:ℚ) (6899481837157,6903159715042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (396449622977312769/500000000000000000:ℚ) (7128328933759,7131794636558)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4112515569967/5000000000000:ℚ) (7519861154107,7522939584535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4568801123907/5000000000000:ℚ) (8767290394325,8768946736734)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908)⟩,⟨powerIntervalFromScaled (161733600507058537/500000000000000000:ℚ) (1927443879048,1932005894811), powerIntervalFromScaled (907912264523202759/1000000000000000000:ℚ) (8685562654517,8687320384940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (205897208952658537/500000000000000000:ℚ) (2741122032910,2746220834300), powerIntervalFromScaled (982188539456002759/1000000000000000000:ℚ) (9741246291845,9741612998127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (1622140643/1070728000:ℚ) (24733887103712,24836847321813)⟩,⟨powerIntervalFromScaled (251174335030158537/500000000000000000:ℚ) (3663124714798,3668410913842), powerIntervalFromScaled (1108859855713702759/1000000000000000000:ℚ) (11624339538161,11626855771446)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908), powerIntervalFromScaled (978180511/642436800:ℚ) (25005937331189,25111290047671)⟩,⟨powerIntervalFromScaled (648213610612474001/1000000000000000000:ℚ) (5313128537262,5317955468050), powerIntervalFromScaled (980567113577097333/1000000000000000000:ℚ) (9717797370441,9718196825423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1622140643/1070728000:ℚ) (24733887103712,24836847321813), powerIntervalFromScaled (845802061/535364000:ℚ) (27101334299922,27225562984469)⟩,⟨powerIntervalFromScaled (847452251562174001/1000000000000000000:ℚ) (7854898479261,7857622232651), powerIntervalFromScaled (1191994407256897333/1000000000000000000:ℚ) (12915244362941,12919996351151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (25005937331189,25111290047671), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (385294640800710057/500000000000000000:ℚ) (6837650404095,6841383755105), powerIntervalFromScaled (281832029223555251/250000000000000000:ℚ) (11907418481837,11910408065923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (417545270647210057/500000000000000000:ℚ) (7688321398999,7691224112252), powerIntervalFromScaled (295487226222105251/250000000000000000:ℚ) (12757007037522,12761474580815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/535364000:ℚ) (27101334299922,27225562984469), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (490064489237360057/500000000000000000:ℚ) (9711464148930,9711872434964), powerIntervalFromScaled (337329686807205251/250000000000000000:ℚ) (15471327981713,15481039895707)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187)⟩,⟨powerIntervalFromScaled (55867730243704433/62500000000000000:ℚ) (8490491854582,8492487104170), powerIntervalFromScaled (1275374032880201391/1000000000000000000:ℚ) (14251937325344,14259200358498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (59250120440679433/62500000000000000:ℚ) (9250628658842,9251663386291), powerIntervalFromScaled (1318275348004501391/1000000000000000000:ℚ) (14955586558775,14964245158287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (45763277/26768200:ℚ) (32189744155990,32362830930312)⟩,⟨powerIntervalFromScaled (69612643893035683/62500000000000000:ℚ) (11699887290790,11702528889836), powerIntervalFromScaled (1508008902192701391/1000000000000000000:ℚ) (18191431513811,18207090843513)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31179837299456,31342910388151)⟩,⟨powerIntervalFromScaled (27056831203813559/25000000000000000:ℚ) (11220594924359,11222453277769), powerIntervalFromScaled (645473679431789859/500000000000000000:ℚ) (14506134478466,14513896018486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (28119083923733559/25000000000000000:ℚ) (11867978670033,11870901718293), powerIntervalFromScaled (663754710517039859/500000000000000000:ℚ) (15108424191069,15117392302716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45763277/26768200:ℚ) (32189744155990,32362830930312), powerIntervalFromScaled (3730525639/2141456000:ℚ) (33536111475199,33722775652860)⟩,⟨powerIntervalFromScaled (32816151983706059/25000000000000000:ℚ) (14862653137840,14871124636302), powerIntervalFromScaled (764466942667239859/500000000000000000:ℚ) (18560277365162,18576790403248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31179837299456,31342910388151), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891)⟩,⟨powerIntervalFromScaled (1147410749047893181/1000000000000000000:ℚ) (12217654076549,12221173547233), powerIntervalFromScaled (681477548955967129/500000000000000000:ℚ) (15699602193102,15709788277703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1183615541608393181/1000000000000000000:ℚ) (12783217661696,12787732126343), powerIntervalFromScaled (696427913637267129/500000000000000000:ℚ) (16203795119347,16215045363455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3730525639/2141456000:ℚ) (33536111475199,33722775652860), powerIntervalFromScaled (1899994559/1070728000:ℚ) (34912389203730,35113191288000)⟩,⟨powerIntervalFromScaled (1383038166622193181/1000000000000000000:ℚ) (16037696964343,16048594106353), powerIntervalFromScaled (803156284211417129/500000000000000000:ℚ) (19944189183241,19963997877256)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608)⟩,⟨powerIntervalFromScaled (1212755793319856541/1000000000000000000:ℚ) (13244209221483,13249561451576), powerIntervalFromScaled (358805713655882311/250000000000000000:ℚ) (16926688766932,16939504041563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1242358867921656541/1000000000000000000:ℚ) (13717730092227,13723966921755), powerIntervalFromScaled (364534603898757311/250000000000000000:ℚ) (17321787342287,17335476916110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1070728000:ℚ) (34912389203730,35113191288000), powerIntervalFromScaled (3869452597/2141456000:ℚ) (36318676838720,36534184838405)⟩,⟨powerIntervalFromScaled (1453655735956156541/1000000000000000000:ℚ) (17244274596715,17257791611932), powerIntervalFromScaled (420992566300807311/250000000000000000:ℚ) (21364044222508,21387378062279)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301)⟩,⟨powerIntervalFromScaled (127830107779202663/100000000000000000:ℚ) (14299606726594,14306962750206), powerIntervalFromScaled (1507742182307853797/1000000000000000000:ℚ) (18186745027040,18202393578571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (130098439918922663/100000000000000000:ℚ) (14670709740686,14678797459673), powerIntervalFromScaled (1523347018469753797/1000000000000000000:ℚ) (18461570368689,18477853901393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3869452597/2141456000:ℚ) (36318676838720,36534184838405), powerIntervalFromScaled (984729019/535364000:ℚ) (37755072396750,37985861733780)⟩,⟨powerIntervalFromScaled (152449121033782663/100000000000000000:ℚ) (18481772150519,18498102592966), powerIntervalFromScaled (1761898247755753797/1000000000000000000:ℚ) (22819222051235,22846309918103)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35943011261250,36154565709460)⟩,⟨powerIntervalFromScaled (690343699660956227/500000000000000000:ℚ) (15998005654681,16008818784364), powerIntervalFromScaled (754356084293698209/500000000000000000:ℚ) (18203790294868,18219478056134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760)⟩,⟨powerIntervalFromScaled (698065665802206227/500000000000000000:ℚ) (16259330318970,16270699171927), powerIntervalFromScaled (760269515058698209/500000000000000000:ℚ) (18412022064746,18428190678307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (984729019/535364000:ℚ) (37755072396750,37985861733780), powerIntervalFromScaled (7947295631/4282912000:ℚ) (38484590884116,38723238965049)⟩,⟨powerIntervalFromScaled (816092560949056227/500000000000000000:ℚ) (20413825528475,20434784575379), powerIntervalFromScaled (882789747073148209/500000000000000000:ℚ) (22888703442563,22915973972064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35943011261250,36154565709460), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376)⟩,⟨powerIntervalFromScaled (353582810025029879/250000000000000000:ℚ) (16568986514078,16581021698175), powerIntervalFromScaled (1544414787383548127/1000000000000000000:ℚ) (18834649221581,18851804168665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (356508780701229879/250000000000000000:ℚ) (16769083184012,16781553390185), powerIntervalFromScaled (1552381654959248127/1000000000000000000:ℚ) (18976338980204,18993827679809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7947295631/4282912000:ℚ) (38484590884116,38723238965049), powerIntervalFromScaled (801675911/428291200:ℚ) (39221672461874,39468325881618)⟩,⟨powerIntervalFromScaled (417122300596679879/250000000000000000:ℚ) (21078559833758,21101173659999), powerIntervalFromScaled (1803997950407748127/1000000000000000000:ℚ) (23617765037081,23646970391040)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37371417237323,37598099790137)⟩,⟨powerIntervalFromScaled (724011476566300849/500000000000000000:ℚ) (17147029371643,17160330610295), powerIntervalFromScaled (1580174125127471391/1000000000000000000:ℚ) (19473221247375,19491892337510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (727953145622600849/500000000000000000:ℚ) (17283176697883,17296780254197), powerIntervalFromScaled (1584198773518971391/1000000000000000000:ℚ) (19545508166771,19564352806179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/428291200:ℚ) (39221672461874,39468325881618), powerIntervalFromScaled (8086222589/4282912000:ℚ) (39966328986690,40221135241995)⟩,⟨powerIntervalFromScaled (852422704891150849/500000000000000000:ℚ) (21750900622371,21775218905784), powerIntervalFromScaled (1842477670313271391/1000000000000000000:ℚ) (24355130867694,24386326091442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37371417237323,37598099790137), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (740880861866037231/500000000000000000:ℚ) (17732067011806,17746678221761), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (742871915406337231/500000000000000000:ℚ) (17801522529202,17816291124179), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8086222589/4282912000:ℚ) (39966328986690,40221135241995), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (870626449334387231/500000000000000000:ℚ) (22430782973016,22456855301181), powerIntervalFromScaled (1881017720740288829/1000000000000000000:ℚ) (25100735231124,25133975289229)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (1663145097/4282912000:ℚ) (1259877341113,1271851350099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (505995851280401391/1000000000000000000:ℚ) (3701984111932,3707270214134)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662)⟩,⟨powerIntervalFromScaled (136172931408160057/500000000000000000:ℚ) (1499691310652,1503782638507), powerIntervalFromScaled (566298849558697333/1000000000000000000:ℚ) (4362785699232,4367985111448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1663145097/4282912000:ℚ) (1259877341113,1271851350099), powerIntervalFromScaled (4253796047/8565824000:ℚ) (2159018984719,2174184453675)⟩,⟨powerIntervalFromScaled (153978551557510057/500000000000000000:ℚ) (1794125068737,1798556638028), powerIntervalFromScaled (598830374698697333/1000000000000000000:ℚ) (4733142834699,4738229236989)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662), powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928)⟩,⟨powerIntervalFromScaled (207275853319308537/500000000000000000:ℚ) (2767936331028,2773046247623), powerIntervalFromScaled (55639174637383311/100000000000000000:ℚ) (4251897879635,4257122514576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/8565824000:ℚ) (2159018984719,2174184453675), powerIntervalFromScaled (9435097947/17131648000:ℚ) (2708161267444,2724363478728)⟩,⟨powerIntervalFromScaled (225241895829308537/500000000000000000:ℚ) (3124758107623,3129981742933), powerIntervalFromScaled (59192947878143311/100000000000000000:ℚ) (4653788604726,4658902838317)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928), powerIntervalFromScaled (919405471/1511616000:ℚ) (3365919087331,3382696357843)⟩,⟨powerIntervalFromScaled (467716085108195661/1000000000000000000:ℚ) (3300639118408,3305896821054), powerIntervalFromScaled (538756921079433969/1000000000000000000:ℚ) (4056753121258,4062011992649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886)⟩,⟨powerIntervalFromScaled (565050220403895661/1000000000000000000:ℚ) (4348760710236,4353963538268), powerIntervalFromScaled (632517566684733969/1000000000000000000:ℚ) (5126506197259,5131427040662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9435097947/17131648000:ℚ) (2708161267444,2724363478728), powerIntervalFromScaled (1164570691/2015488000:ℚ) (3008226618261,3024772342975)⟩,⟨powerIntervalFromScaled (503508486594995661/1000000000000000000:ℚ) (3675468154205,3680754386339), powerIntervalFromScaled (574649566739233969/1000000000000000000:ℚ) (4456947574030,4462122387067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3365919087331,3382696357843), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (474000778321904321/1000000000000000000:ℚ) (3365532978944,3370799812552), powerIntervalFromScaled (543963214799302759/1000000000000000000:ℚ) (4114065026766,4119315212804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (641187461410502759/1000000000000000000:ℚ) (5229329888405,5234200172481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1164570691/2015488000:ℚ) (3008226618261,3024772342975), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (509449036941204321/1000000000000000000:ℚ) (3738895176284,3744180643999), powerIntervalFromScaled (579732461706302759/1000000000000000000:ℚ) (4514570455772,4519728802745)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012)⟩,⟨powerIntervalFromScaled (59530400115861771/125000000000000000:ℚ) (3388783541321,3394053207349), powerIntervalFromScaled (136284589200539257/250000000000000000:ℚ) (4127036151843,4132284212522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (21652713453/34263296000:ℚ) (3660127271083,3676963808037)⟩,⟨powerIntervalFromScaled (63892472965549271/125000000000000000:ℚ) (3757009494636,3762294459255), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4179553881760,4196236226425)⟩,⟨powerIntervalFromScaled (245936665476949461/500000000000000000:ℚ) (3552234008334,3557517207268), powerIntervalFromScaled (527565572718419179/1000000000000000000:ℚ) (3934416402044,3939689902721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522)⟩,⟨powerIntervalFromScaled (298500234372099461/500000000000000000:ℚ) (4712059440607,4717153424933), powerIntervalFromScaled (631198148145619179/1000000000000000000:ℚ) (5110914471276,5115842724276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21652713453/34263296000:ℚ) (3660127271083,3676963808037), powerIntervalFromScaled (44232932759/68526592000:ℚ) (3833996014066,3850816207474)⟩,⟨powerIntervalFromScaled (263207666424499461/500000000000000000:ℚ) (3921909619370,3927184310742), powerIntervalFromScaled (562469077325619179/1000000000000000000:ℚ) (4319813578234,4325023250852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4179553881760,4196236226425), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967)⟩,⟨powerIntervalFromScaled (489861782655899567/1000000000000000000:ℚ) (3531063000473,3536345066206), powerIntervalFromScaled (262631047109265701/500000000000000000:ℚ) (3909382809075,3914658635645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (596412266030999567/1000000000000000000:ℚ) (4705288709470,4710385099999), powerIntervalFromScaled (315192701668515701/500000000000000000:ℚ) (5101317605506,5106250385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44232932759/68526592000:ℚ) (3833996014066,3850816207474), powerIntervalFromScaled (11290109653/17131648000:ℚ) (4012257968748,4029024034427)⟩,⟨powerIntervalFromScaled (523996236509899567/1000000000000000000:ℚ) (3895647215516,3900924220577), powerIntervalFromScaled (279908940493965701/500000000000000000:ℚ) (4290144181834,4295360580822)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642)⟩,⟨powerIntervalFromScaled (97370442529087449/200000000000000000:ℚ) (3499462504127,3504742538984), powerIntervalFromScaled (521959372698674511/1000000000000000000:ℚ) (3873577515499,3878856268378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880)⟩,⟨powerIntervalFromScaled (118955965024327449/200000000000000000:ℚ) (4686513925623,4691616915173), powerIntervalFromScaled (628527826407974511/1000000000000000000:ℚ) (5079404704655,5084347723315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/17131648000:ℚ) (4012257968748,4029024034427), powerIntervalFromScaled (9217588893/13705318400:ℚ) (4194930492121,4211603589255)⟩,⟨powerIntervalFromScaled (104105161576827449/200000000000000000:ℚ) (3858068304236,3863348177416), powerIntervalFromScaled (556114167100274511/1000000000000000000:ℚ) (4248803952323,4254029231977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944)⟩,⟨powerIntervalFromScaled (482847221396645551/1000000000000000000:ℚ) (3457548902046,3462825610399), powerIntervalFromScaled (32353766304673651/62500000000000000:ℚ) (3827125721590,3832407562078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (592105288259745551/1000000000000000000:ℚ) (4655805016278,4660918566579), powerIntervalFromScaled (39101735673767401/62500000000000000:ℚ) (5045253578031,5050212283242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9217588893/13705318400:ℚ) (4194930492121,4211603589255), powerIntervalFromScaled (23507725159/34263296000:ℚ) (4382030654751,4398570900040)⟩,⟨powerIntervalFromScaled (516006311887045551/1000000000000000000:ℚ) (3809301848394,3814584659245), powerIntervalFromScaled (34460026450404901/62500000000000000:ℚ) (4195928327321,4201164123251)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194)⟩,⟨powerIntervalFromScaled (119462385781221751/250000000000000000:ℚ) (3405469815540,3410741373023), powerIntervalFromScaled (512367760540356399/1000000000000000000:ℚ) (3770183035871,3775467555818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787)⟩,⟨powerIntervalFromScaled (147097735891396751/250000000000000000:ℚ) (4613262550620,4618390250413), powerIntervalFromScaled (621687752354856399/1000000000000000000:ℚ) (4998972082514,5003951516167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23507725159/34263296000:ℚ) (4382030654751,4398570900040), powerIntervalFromScaled (47942956171/68526592000:ℚ) (4573575251135,4589941732475)⟩,⟨powerIntervalFromScaled (127610038674196751/250000000000000000:ℚ) (3749510472109,3754795660247), powerIntervalFromScaled (545559294206156399/1000000000000000000:ℚ) (4131685548234,4136932832836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575)⟩,⟨powerIntervalFromScaled (235931026532395613/500000000000000000:ℚ) (3343404560328,3348668483996), powerIntervalFromScaled (3953789304799351/7812500000000000:ℚ) (3702935903708,3708221996164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (291819615859595613/500000000000000000:ℚ) (4559017942895,4564162866753), powerIntervalFromScaled (19272201790363029/31250000000000000:ℚ) (4940698322062,4945702979833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47942956171/68526592000:ℚ) (4573575251135,4589941732475), powerIntervalFromScaled (6108807753/8565824000:ℚ) (4769580809480,4785731599218)⟩,⟨powerIntervalFromScaled (251914945350245613/500000000000000000:ℚ) (3678891032731,3684177263492), powerIntervalFromScaled (16834799700981779/31250000000000000:ℚ) (4056277190782,4061536129454)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861)⟩,⟨powerIntervalFromScaled (89030544889578207/200000000000000000:ℚ) (3070963455928,3076173867878), powerIntervalFromScaled (509937964361657037/1000000000000000000:ℚ) (3744130615647,3749415950877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (111851421925978207/200000000000000000:ℚ) (4283876863360,4289094645602), powerIntervalFromScaled (621821316607057037/1000000000000000000:ℚ) (5000538799897,5005517541877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6108807753/8565824000:ℚ) (4769580809480,4785731599218), powerIntervalFromScaled (5072547373/6852659200:ℚ) (5175039648478,5190629273648)⟩,⟨powerIntervalFromScaled (95142175973838207/200000000000000000:ℚ) (3383259614216,3388528628118), powerIntervalFromScaled (541948862520257037/1000000000000000000:ℚ) (4091860659343,4097114347252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473)⟩,⟨powerIntervalFromScaled (427473151132133409/1000000000000000000:ℚ) (2894682744508,2899840209614), powerIntervalFromScaled (491285899188216351/1000000000000000000:ℚ) (3546047332745,3551330219317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/6852659200:ℚ) (5175039648478,5190629273648), powerIntervalFromScaled (13145121359/17131648000:ℚ) (5598534411329,5613383288335)⟩,⟨powerIntervalFromScaled (456400760645933409/1000000000000000000:ℚ) (3184807752398,3190044578477), powerIntervalFromScaled (521896083958716351/1000000000000000000:ℚ) (3872892405118,3878171209371)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473), powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268)⟩,⟨powerIntervalFromScaled (181040201606070491/500000000000000000:ℚ) (2272071541331,2276911367775), powerIntervalFromScaled (484689795794785881/1000000000000000000:ℚ) (3476812346263,3482090673552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (240991534579320491/500000000000000000:ℚ) (3448526106512,3453802003624), powerIntervalFromScaled (601120938506085881/1000000000000000000:ℚ) (4759575404686,4764652110889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13145121359/17131648000:ℚ) (5598534411329,5613383288335), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170)⟩,⟨powerIntervalFromScaled (193537535010970491/500000000000000000:ℚ) (2504438842583,2509422754140), powerIntervalFromScaled (513676597205185881/1000000000000000000:ℚ) (3784239981876,3789523954448)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226307804532012769/500000000000000000:ℚ) (3146351883240,3151580451129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (238838884036012769/500000000000000000:ℚ) (3403684229563,3408955590263)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (5373168509/4282912000:ℚ) (16394986183320,16432209683294)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2577654841647/5000000000000:ℚ) (3804184124781,3809467192147)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (720677307279285881/1000000000000000000:ℚ) (6201323037472,6205579302372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5373168509/4282912000:ℚ) (16394986183320,16432209683294), powerIntervalFromScaled (11673842871/8565824000:ℚ) (19637646532031,19698533058675)⟩,⟨powerIntervalFromScaled (75778485113198207/200000000000000000:ℚ) (2427585886017,2432525719956), powerIntervalFromScaled (788003344205585881/1000000000000000000:ℚ) (7064214343602,7067740567695)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006)⟩,⟨powerIntervalFromScaled (116650816539207449/200000000000000000:ℚ) (4554630004659,4559776281445), powerIntervalFromScaled (6279706082386851/7812500000000000:ℚ) (7271764165494,7275091487303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253)⟩,⟨powerIntervalFromScaled (94933841946267449/200000000000000000:ℚ) (3372458344143,3377726045460), powerIntervalFromScaled (21896904089694279/31250000000000000:ℚ) (5952181041915,5956617021787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11673842871/8565824000:ℚ) (19637646532031,19698533058675), powerIntervalFromScaled (4855038319/3426329600:ℚ) (21378266270493,21452905378048)⟩,⟨powerIntervalFromScaled (130014164002547449/200000000000000000:ℚ) (5335348781419,5340163897143), powerIntervalFromScaled (13843463333589327/15625000000000000:ℚ) (8381227548700,8383353039835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (84969519370574271/125000000000000000:ℚ) (5694438714510,5699044853012), powerIntervalFromScaled (459313537633165701/500000000000000000:ℚ) (8835489939028,8837060839210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (72181556185549271/125000000000000000:ℚ) (4488694022548,4493859895273), powerIntervalFromScaled (411408458716665701/500000000000000000:ℚ) (7524046569779,7527120699572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4855038319/3426329600:ℚ) (21378266270493,21452905378048), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (95160348947174271/125000000000000000:ℚ) (6717525466732,6721364290260), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969)⟩,⟨powerIntervalFromScaled (810926452060604321/1000000000000000000:ℚ) (7365968318008,7369202541928), powerIntervalFromScaled (942479394329302759/1000000000000000000:ℚ) (9172125038416,9173263242968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584)⟩,⟨powerIntervalFromScaled (715893108651304321/1000000000000000000:ℚ) (6141363153123,6145664003811), powerIntervalFromScaled (850695005490802759/1000000000000000000:ℚ) (7898780910390,7901456671602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3019582397/2015488000:ℚ) (24139892771208,24237677541932)⟩,⟨powerIntervalFromScaled (908211574686404321/1000000000000000000:ℚ) (8689739794212,8691492369306), powerIntervalFromScaled (1048942877725602759/1000000000000000000:ℚ) (10720809124024,10721882176490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583)⟩,⟨powerIntervalFromScaled (859034461243195661/1000000000000000000:ℚ) (8011986581392,8014536924872), powerIntervalFromScaled (995696218441933969/1000000000000000000:ℚ) (9937282085820,9937371860826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (768010776408795661/1000000000000000000:ℚ) (6804300934604,6808063873121), powerIntervalFromScaled (908192969413433969/1000000000000000000:ℚ) (8689480122661,8691233018320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3019582397/2015488000:ℚ) (24139892771208,24237677541932), powerIntervalFromScaled (26130203301/17131648000:ℚ) (25100891633216,25207082640964)⟩,⟨powerIntervalFromScaled (964594998013295661/1000000000000000000:ℚ) (9487762731662,9488479119513), powerIntervalFromScaled (1110793957580033969/1000000000000000000:ℚ) (11653884973679,11656450151419)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661)⟩,⟨powerIntervalFromScaled (463396253490772957/500000000000000000:ℚ) (8950285278230,8951710657841), powerIntervalFromScaled (100288869311943311/100000000000000000:ℚ) (10042105047015,10042165720700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23558920289105,23651708484794)⟩,⟨powerIntervalFromScaled (420014977698772957/500000000000000000:ℚ) (7754746492164,7757578456883), powerIntervalFromScaled (91762222573273311/100000000000000000:ℚ) (8821395296569,8822983916981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26130203301/17131648000:ℚ) (25100891633216,25207082640964), powerIntervalFromScaled (105448319057/68526592000:ℚ) (25589013856801,25699540286992)⟩,⟨powerIntervalFromScaled (520447051054922957/500000000000000000:ℚ) (10601193047500,10602083069415), powerIntervalFromScaled (112240540595253311/100000000000000000:ℚ) (11831755292156,11834617397092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125)⟩,⟨powerIntervalFromScaled (950791755699956299/1000000000000000000:ℚ) (9290366389652,9291348373350), powerIntervalFromScaled (1028385327929965133/1000000000000000000:ℚ) (10416132561458,10416743250921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23558920289105,23651708484794), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (866254491127456299/1000000000000000000:ℚ) (8110404544760,8112843987956), powerIntervalFromScaled (945420018537665133/1000000000000000000:ℚ) (9213900259831,9214983519097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105448319057/68526592000:ℚ) (25589013856801,25699540286992), powerIntervalFromScaled (10637582491/6852659200:ℚ) (26082228751530,26197179605939)⟩,⟨powerIntervalFromScaled (1069263847897056299/1000000000000000000:ℚ) (11024671358200,11026217960038), powerIntervalFromScaled (1152389110411365133/1000000000000000000:ℚ) (12294945544084,12298598806707)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667)⟩,⟨powerIntervalFromScaled (194917731784004699/200000000000000000:ℚ) (9631491233635,9632010523152), powerIntervalFromScaled (105368620132735211/100000000000000000:ℚ) (10791498284695,10792680407153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503)⟩,⟨powerIntervalFromScaled (178468009504004699/200000000000000000:ℚ) (8469112461608,8471133354650), powerIntervalFromScaled (97308660051095211/100000000000000000:ℚ) (9609845314161,9610394485095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/6852659200:ℚ) (26082228751530,26197179605939), powerIntervalFromScaled (107303330763/68526592000:ℚ) (26580544351535,26700009226863)⟩,⟨powerIntervalFromScaled (219499615661884699/200000000000000000:ℚ) (11451252153616,11453483835294), powerIntervalFromScaled (118224529684695211/100000000000000000:ℚ) (12761667059231,12766142939068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893)⟩,⟨powerIntervalFromScaled (499090430427058537/500000000000000000:ℚ) (9973475008938,9973513046090), powerIntervalFromScaled (539394369651817029/500000000000000000:ℚ) (11168011658200,11169785854308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (459142215585608537/500000000000000000:ℚ) (8830683005510,8832259952747), powerIntervalFromScaled (500309785090867029/500000000000000000:ℚ) (10009026065856,10009039051025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107303330763/68526592000:ℚ) (26580544351535,26700009226863), powerIntervalFromScaled (13528854577/8565824000:ℚ) (27083968633709,27208037718094)⟩,⟨powerIntervalFromScaled (562797287342458537/500000000000000000:ℚ) (11880756297661,11883700881414), powerIntervalFromScaled (605985768711867029/500000000000000000:ℚ) (13231735590177,13237064843829)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038)⟩,⟨powerIntervalFromScaled (1021566064081561121/1000000000000000000:ℚ) (10315676556237,10316137593725), powerIntervalFromScaled (1103690432413797333/1000000000000000000:ℚ) (11545486686500,11547872823831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736)⟩,⟨powerIntervalFromScaled (944085505447761121/1000000000000000000:ℚ) (9194934444602,9196042682588), powerIntervalFromScaled (1028016588983597333/1000000000000000000:ℚ) (10410692790069,10411295339907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13528854577/8565824000:ℚ) (27083968633709,27208037718094), powerIntervalFromScaled (109158342469/68526592000:ℚ) (27592509518606,27721273588175)⟩,⟨powerIntervalFromScaled (1153551175537561121/1000000000000000000:ℚ) (12313009150291,12316693782176), powerIntervalFromScaled (1241565467627497333/1000000000000000000:ℚ) (13704971264295,13711183946234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668)⟩,⟨powerIntervalFromScaled (1044742026781559881/1000000000000000000:ℚ) (10658326105913,10659303308839), powerIntervalFromScaled (564194416330237959/500000000000000000:ℚ) (11923741713326,11926758890151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (969741187752359881/1000000000000000000:ℚ) (9561690197101,9562305593442), powerIntervalFromScaled (527637689086137959/500000000000000000:ℚ) (10815214136521,10816433001019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109158342469/68526592000:ℚ) (27592509518606,27721273588175), powerIntervalFromScaled (55042924161/34263296000:ℚ) (28106174871310,28239725286792)⟩,⟨powerIntervalFromScaled (1181365773812759881/1000000000000000000:ℚ) (12747840318478,12752291470129), powerIntervalFromScaled (635512391586437959/500000000000000000:ℚ) (14181198348971,14188323812610)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749)⟩,⟨powerIntervalFromScaled (215927359206281453/200000000000000000:ℚ) (11180802197456,11182596831527), powerIntervalFromScaled (1129055879138860869/1000000000000000000:ℚ) (11934010403465,11937044954947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26216239040206,26332399537313)⟩,⟨powerIntervalFromScaled (201435936570481453/200000000000000000:ℚ) (10104751974654,10104903393234), powerIntervalFromScaled (1057247070295260869/1000000000000000000:ℚ) (10844661074778,10845925664480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55042924161/34263296000:ℚ) (28106174871310,28239725286792), powerIntervalFromScaled (13005835441/8061952000:ℚ) (28364931665974,28500909696457)⟩,⟨powerIntervalFromScaled (244193310041181453/200000000000000000:ℚ) (13375022672617,13380616877618), powerIntervalFromScaled (1274098086209660869/1000000000000000000:ℚ) (14231173077842,14238395677194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362)⟩,⟨powerIntervalFromScaled (1091203930268473317/1000000000000000000:ℚ) (11355717019453,11357793253943), powerIntervalFromScaled (570555401228995807/500000000000000000:ℚ) (12120063687578,12123415235436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26216239040206,26332399537313), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989)⟩,⟨powerIntervalFromScaled (1020042731222973317/1000000000000000000:ℚ) (10293277758074,10293705619078), powerIntervalFromScaled (535311483910345807/500000000000000000:ℚ) (11045089259553,11046668117593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13005835441/8061952000:ℚ) (28364931665974,28500909696457), powerIntervalFromScaled (4440534167/2741063680:ℚ) (28624972502297,28763401205673)⟩,⟨powerIntervalFromScaled (1234911993799773317/1000000000000000000:ℚ) (13598122052562,13604133183019), powerIntervalFromScaled (644288244494545807/500000000000000000:ℚ) (14467344882692,14475029934536)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255)⟩,⟨powerIntervalFromScaled (137839719068051483/125000000000000000:ℚ) (11530668534132,11533030310048), powerIntervalFromScaled (576556674117273523/500000000000000000:ℚ) (12306202411149,12309875217964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26715932872795,26836631677696)⟩,⟨powerIntervalFromScaled (129108565956001483/125000000000000000:ℚ) (10482341554516,10483051640944), powerIntervalFromScaled (541981418539323523/500000000000000000:ℚ) (11246119663124,11248018995860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4440534167/2741063680:ℚ) (28624972502297,28763401205673), powerIntervalFromScaled (222954214203/137053184000:ℚ) (28886298348192,29027200854497)⟩,⟨powerIntervalFromScaled (156102627240213983/125000000000000000:ℚ) (13821787679719,13828222087437), powerIntervalFromScaled (651509877379373523/500000000000000000:ℚ) (14704153951033,14712308280759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255), powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382)⟩,⟨powerIntervalFromScaled (1114177999908874001/1000000000000000000:ℚ) (11705636286990,11708287454886), powerIntervalFromScaled (582531616681422347/500000000000000000:ℚ) (12492405452658,12496403687295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26715932872795,26836631677696), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (1045656828470474001/1000000000000000000:ℚ) (10671923017191,10672921033105), powerIntervalFromScaled (548633207790422347/500000000000000000:ℚ) (11447731437455,11449957370070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (222954214203/137053184000:ℚ) (28886298348192,29027200854497), powerIntervalFromScaled (27985215007/17131648000:ℚ) (29148910168264,29292309679469)⟩,⟨powerIntervalFromScaled (1262693376010174001/1000000000000000000:ℚ) (14045999611292,14052863563915), powerIntervalFromScaled (658713808985772347/500000000000000000:ℚ) (14941579798895,14950210145489)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927)⟩,⟨powerIntervalFromScaled (281396103092514327/250000000000000000:ℚ) (11880600054716,11883544375017), powerIntervalFromScaled (294240044480355251/250000000000000000:ℚ) (12678651919650,12682979657550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998)⟩,⟨powerIntervalFromScaled (264601848225389327/250000000000000000:ℚ) (10862002053319,10863293623986), powerIntervalFromScaled (277633360982130251/250000000000000000:ℚ) (11649903984319,11652462560925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/17131648000:ℚ) (29148910168264,29292309679469), powerIntervalFromScaled (224809225909/137053184000:ℚ) (29412808923830,29558728713644)⟩,⟨powerIntervalFromScaled (319132206098514327/250000000000000000:ℚ) (14270738121503,14278037802671), powerIntervalFromScaled (332949954048280251/250000000000000000:ℚ) (15179602156813,15188715172978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323)⟩,⟨powerIntervalFromScaled (1136936732829584909/1000000000000000000:ℚ) (12055539840239,12058780983576), powerIntervalFromScaled (594401952551774281/500000000000000000:ℚ) (12864921143918,12869582367400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1071119982956284909/1000000000000000000:ℚ) (11052558817153,11054149489187), powerIntervalFromScaled (561881832871674281/500000000000000000:ℚ) (11852616948563,11855514132314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (224809225909/137053184000:ℚ) (29412808923830,29558728713644), powerIntervalFromScaled (112868365881/68526592000:ℚ) (29677995572948,29826458986616)⟩,⟨powerIntervalFromScaled (1290327122228284909/1000000000000000000:ℚ) (14495983696400,14503725205908), powerIntervalFromScaled (673068045016424281/500000000000000000:ℚ) (15418200964782,15427803217068)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270)⟩,⟨powerIntervalFromScaled (574117353510539109/500000000000000000:ℚ) (12230435867991,12233977415536), powerIntervalFromScaled (300148535287336213/250000000000000000:ℚ) (13051192676874,13056191275443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785)⟩,⟨powerIntervalFromScaled (541897181696489109/500000000000000000:ℚ) (11243573703330,11245468944843), powerIntervalFromScaled (284239206900211213/250000000000000000:ℚ) (12055850211680,12059091884894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112868365881/68526592000:ℚ) (29677995572948,29826458986616), powerIntervalFromScaled (45332847523/27410636800:ℚ) (29944471070441,30095501524542)⟩,⟨powerIntervalFromScaled (652044015716439109/500000000000000000:ℚ) (14721717028883,14729906382848), powerIntervalFromScaled (340109045769136213/250000000000000000:ℚ) (15657356367403,15667454336334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757)⟩,⟨powerIntervalFromScaled (289869520862104767/250000000000000000:ℚ) (12405268579321,12409114023130), powerIntervalFromScaled (606165307640268197/500000000000000000:ℚ) (13237446285101,13242786055757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (274107575413154767/250000000000000000:ℚ) (11435027340492,11437232541251), powerIntervalFromScaled (575056339482968197/500000000000000000:ℚ) (12259583885657,12263175849940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45332847523/27410636800:ℚ) (29944471070441,30095501524542), powerIntervalFromScaled (56897935867/34263296000:ℚ) (30212236367919,30365857350172)⟩,⟨powerIntervalFromScaled (329452829158079767/250000000000000000:ℚ) (14947919013912,14956562144940), powerIntervalFromScaled (687349920911018197/500000000000000000:ℚ) (15897048709224,15907648789437)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079)⟩,⟨powerIntervalFromScaled (1170666613328833217/1000000000000000000:ℚ) (12580018628133,12584171371496), powerIntervalFromScaled (1224013059637542107/1000000000000000000:ℚ) (13423661946084,13429346593641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010)⟩,⟨powerIntervalFromScaled (1109027567802433217/1000000000000000000:ℚ) (11626900585216,11629421056810), powerIntervalFromScaled (1163230972130642107/1000000000000000000:ℚ) (12463798307091,12467746283470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56897935867/34263296000:ℚ) (30212236367919,30365857350172), powerIntervalFromScaled (228519249321/137053184000:ℚ) (30481292413806,30637527482870)⟩,⟨powerIntervalFromScaled (1331496745098433217/1000000000000000000:ℚ) (15174570743912,15183673501275), powerIntervalFromScaled (1388926815616642107/1000000000000000000:ℚ) (16137258530265,16148367030647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856)⟩,⟨powerIntervalFromScaled (590900025267536927/500000000000000000:ℚ) (12754666876652,12759130234440), powerIntervalFromScaled (1235641209217997131/1000000000000000000:ℚ) (13609819844091,13615852981499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (560792967239486927/500000000000000000:ℚ) (11819174516176,11822015492177), powerIntervalFromScaled (1176311462153897131/1000000000000000000:ℚ) (12668474031553,12672783660619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (228519249321/137053184000:ℚ) (30481292413806,30637527482870), powerIntervalFromScaled (114723377587/68526592000:ℚ) (30751640153361,30910512938641)⟩,⟨powerIntervalFromScaled (672572043346886927/500000000000000000:ℚ) (15401653504350,15411221654161), powerIntervalFromScaled (1403116856596497131/1000000000000000000:ℚ) (16377966561699,16389589705539)⟩⟩])

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758)⟩,⟨powerIntervalFromScaled (149951497557438671/125000000000000000:ℚ) (13035643694762,13040613983741), powerIntervalFromScaled (1234775060387906491/1000000000000000000:ℚ) (13595925771439,13601932771669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28635367380744,28773894275408)⟩,⟨powerIntervalFromScaled (142604875719176171/125000000000000000:ℚ) (12115858898442,12119203236530), powerIntervalFromScaled (1176177674152906491/1000000000000000000:ℚ) (12666375311888,12670681208307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114723377587/68526592000:ℚ) (30751640153361,30910512938641), powerIntervalFromScaled (459821016201/274106368000:ℚ) (30887298702797,31047499229269)⟩,⟨powerIntervalFromScaled (170685867842013671/125000000000000000:ℚ) (15742100814398,15752375707227), powerIntervalFromScaled (1403538169539006491/1000000000000000000:ℚ) (16385130424784,16396768963746)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054)⟩,⟨powerIntervalFromScaled (301293038829537467/250000000000000000:ℚ) (13123745671679,13128876717690), powerIntervalFromScaled (1240512732008861039/1000000000000000000:ℚ) (13688047760028,13694228438642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28635367380744,28773894275408), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907)⟩,⟨powerIntervalFromScaled (286781459138937467/250000000000000000:ℚ) (12213235296875,12216747139871), powerIntervalFromScaled (1182651836994161039/1000000000000000000:ℚ) (12768059753225,12772547073258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (459821016201/274106368000:ℚ) (30887298702797,31047499229269), powerIntervalFromScaled (230374261027/137053184000:ℚ) (31023280528701,31184814730157)⟩,⟨powerIntervalFromScaled (343079742190262467/250000000000000000:ℚ) (15856960226742,15867475964164), powerIntervalFromScaled (1410567649819161039/1000000000000000000:ℚ) (16504802088833,16516698467837)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579)⟩,⟨powerIntervalFromScaled (605359222806843353/500000000000000000:ℚ) (13211812747599,13217105338500), powerIntervalFromScaled (1246236656829728603/1000000000000000000:ℚ) (13780143102116,13786498301715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907), powerIntervalFromScaled (267589434421/164463820800:ℚ) (28896744482054,29037746103370)⟩,⟨powerIntervalFromScaled (576701421365543353/500000000000000000:ℚ) (12310702942858,12314383567656), powerIntervalFromScaled (1189116385908828603/1000000000000000000:ℚ) (12869847126590,12874517222245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230374261027/137053184000:ℚ) (31023280528701,31184814730157), powerIntervalFromScaled (461676027907/274106368000:ℚ) (31159585748350,31322459567372)⟩,⟨powerIntervalFromScaled (689570685799093353/500000000000000000:ℚ) (15971918707087,15982676697280), powerIntervalFromScaled (1417587732309028603/1000000000000000000:ℚ) (16624585845401,16636741558160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (608125410721710057/500000000000000000:ℚ) (13299842598862,13305297511539), powerIntervalFromScaled (312986700713169059/250000000000000000:ℚ) (13872209402167,13878739954050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (28896744482054,29037746103370), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (579834998343960057/500000000000000000:ℚ) (12408259545780,12412110219546), powerIntervalFromScaled (298892822844119059/250000000000000000:ℚ) (12971735084532,12976589297862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461676027907/274106368000:ℚ) (31159585748350,31322459567372), powerIntervalFromScaled (1445636043/856582400:ℚ) (31296214478827,31460433866777)⟩,⟨powerIntervalFromScaled (692977061658760057/500000000000000000:ℚ) (16086973980176,16097975620951), powerIntervalFromScaled (356149596782569059/250000000000000000:ℚ) (16744479359942,16756895889570)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29710398321339,29859173290830)⟩,⟨powerIntervalFromScaled (244353850611863749/200000000000000000:ℚ) (13387832913911,13393450914302), powerIntervalFromScaled (1257643138244501391/1000000000000000000:ℚ) (13964244276706,13970951000887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29159407595931,29302907148737)⟩,⟨powerIntervalFromScaled (233185454196843749/200000000000000000:ℚ) (12505902827645,12509924807826), powerIntervalFromScaled (1202016524035201391/1000000000000000000:ℚ) (13073721292115,13078760955228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1445636043/856582400:ℚ) (31296214478827,31460433866777), powerIntervalFromScaled (463531039613/274106368000:ℚ) (31433166837026,31598737754026)⟩,⟨powerIntervalFromScaled (278551439227963749/200000000000000000:ℚ) (16202123781860,16213370460670), powerIntervalFromScaled (1431599584564101391/1000000000000000000:ℚ) (16864480308935,16877159127957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29710398321339,29859173290830), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408)⟩,⟨powerIntervalFromScaled (1227273710866389831/1000000000000000000:ℚ) (13475781393174,13481563236292), powerIntervalFromScaled (1263325631334504231/1000000000000000000:ℚ) (14056245354206,14063129059440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29159407595931,29302907148737), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868)⟩,⟨powerIntervalFromScaled (1172174638325589831/1000000000000000000:ℚ) (12603630522919,12607825057256), powerIntervalFromScaled (1208452054680504231/1000000000000000000:ℚ) (13175803426778,13181029861847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (463531039613/274106368000:ℚ) (31433166837026,31598737754026), powerIntervalFromScaled (232229272733/137053184000:ℚ) (31570442939645,31737371354574)⟩,⟨powerIntervalFromScaled (1399550562435089831/1000000000000000000:ℚ) (16317365858977,16328858952932), powerIntervalFromScaled (1438591295051104231/1000000000000000000:ℚ) (16984586379799,16997528950158)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29959368120887,30110542407919)⟩,⟨powerIntervalFromScaled (616382082710356593/500000000000000000:ℚ) (13563685748957,13569632178912), powerIntervalFromScaled (31724856265327987/25000000000000000:ℚ) (14148210274983,14155271758785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29423357683565,29569378444424)⟩,⟨powerIntervalFromScaled (589206035782056593/500000000000000000:ℚ) (12701440378386,12705808704926), powerIntervalFromScaled (30371946356590487/25000000000000000:ℚ) (13277979178192,13283393697464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232229272733/137053184000:ℚ) (31570442939645,31737371354574), powerIntervalFromScaled (465386051319/274106368000:ℚ) (31708042903193,31876334793670)⟩,⟨powerIntervalFromScaled (703167097360206593/500000000000000000:ℚ) (16432697969228,16444438845107), powerIntervalFromScaled (36139337229705487/25000000000000000:ℚ) (17104795270749,17118003043819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29959368120887,30110542407919), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383)⟩,⟨powerIntervalFromScaled (1238240587428575209/1000000000000000000:ℚ) (13651543705341,13657655455362), powerIntervalFromScaled (637324482365150751/500000000000000000:ℚ) (14240136691093,14247376739758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29423357683565,29569378444424), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1184639543696375209/1000000000000000000:ℚ) (12799330153002,12803873500109), powerIntervalFromScaled (610646946944850751/500000000000000000:ℚ) (13380246248112,13385850153920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (465386051319/274106368000:ℚ) (31708042903193,31876334793670), powerIntervalFromScaled (116578389293/68526592000:ℚ) (31845966843987,32015628196360)⟩,⟨powerIntervalFromScaled (1413108065659175209/1000000000000000000:ℚ) (16548117881081,16560107895341), powerIntervalFromScaled (726273068864000751/500000000000000000:ℚ) (17225104690705,17238579107304)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30209462903137,30363056996662)⟩,⟨powerIntervalFromScaled (621851473872145059/500000000000000000:ℚ) (13739352998066,13745630790529), powerIntervalFromScaled (128028974249398169/100000000000000000:ℚ) (14332022266225,14339441654854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29688595702882,29837161019887)⟩,⟨powerIntervalFromScaled (595428513931195059/500000000000000000:ℚ) (12897297617756,12902017204123), powerIntervalFromScaled (122770014481648169/100000000000000000:ℚ) (13482602350245,13488396935019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116578389293/68526592000:ℚ) (31845966843987,32015628196360), powerIntervalFromScaled (18689642521/10964254720:ℚ) (31984214878155,32155251687492)⟩,⟨powerIntervalFromScaled (709936074029595059/500000000000000000:ℚ) (16663623373648,16675863872442), powerIntervalFromScaled (145950921157698169/100000000000000000:ℚ) (17345512359185,17359254849580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30209462903137,30363056996662), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455)⟩,⟨powerIntervalFromScaled (19517987771400331/15625000000000000:ℚ) (13827111374447,13833555920893), powerIntervalFromScaled (1285916552868102469/1000000000000000000:ℚ) (14423864675598,14431464168118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29688595702882,29837161019887), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (37408265542003787/31250000000000000:ℚ) (12995340555533,13000237590194), powerIntervalFromScaled (1234096578452602469/1000000000000000000:ℚ) (13585045210113,13591031756388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18689642521/10964254720:ℚ) (31984214878155,32155251687492), powerIntervalFromScaled (234084284439/137053184000:ℚ) (32122787121637,32295205391708)⟩,⟨powerIntervalFromScaled (5572759433091489/3906250000000000:ℚ) (16779212236587,16791704555770), powerIntervalFromScaled (1466462681793402469/1000000000000000000:ℚ) (17466016006179,17480027990102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30460683440553,30616717887303)⟩,⟨powerIntervalFromScaled (627292683725657367/500000000000000000:ℚ) (13914816593252,13921428594414), powerIntervalFromScaled (322882341242941017/250000000000000000:ℚ) (14515661605871,14523441955057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29955122608579,30106255901149)⟩,⟨powerIntervalFromScaled (601630962782007367/500000000000000000:ℚ) (13093456760978,13098532443324), powerIntervalFromScaled (310120791589091017/250000000000000000:ℚ) (13687572564922,13693752345349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234084284439/137053184000:ℚ) (32122787121637,32295205391708), powerIntervalFromScaled (469096074731/274106368000:ℚ) (32261683690180,32435489433454)⟩,⟨powerIntervalFromScaled (716685419594307367/500000000000000000:ℚ) (16894882269990,16907627735136), powerIntervalFromScaled (368351629896716017/250000000000000000:ℚ) (17586613372072,17600896258726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30460683440553,30616717887303), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586)⟩,⟨powerIntervalFromScaled (630002684640317077/500000000000000000:ℚ) (14002466424621,14009246570447), powerIntervalFromScaled (648564074038447339/500000000000000000:ℚ) (14607410755030,14615372702526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29955122608579,30106255901149), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (604724643041617077/500000000000000000:ℚ) (13191644040361,13196899560145), powerIntervalFromScaled (623429940116847339/500000000000000000:ℚ) (13790182163425,13796556440785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (469096074731/274106368000:ℚ) (32261683690180,32435489433454), powerIntervalFromScaled (58752947573/34263296000:ℚ) (32400904699349,32576103936973)⟩,⟨powerIntervalFromScaled (720052697121667077/500000000000000000:ℚ) (17010631284275,17023631210688), powerIntervalFromScaled (740170348157797339/500000000000000000:ℚ) (17707302207514,17721857395589)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30713030503189,30871525907528)⟩,⟨powerIntervalFromScaled (1265411194291106661/1000000000000000000:ℚ) (14090058649953,14097007619630), powerIntervalFromScaled (1302712871607735531/1000000000000000000:ℚ) (14699109832310,14707254108654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30222939352136,30376664110823)⟩,⟨powerIntervalFromScaled (1215626552601006661/1000000000000000000:ℚ) (13289900211452,13295336748810), powerIntervalFromScaled (1253226691937235531/1000000000000000000:ℚ) (13892871765800,13899441793013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/34263296000:ℚ) (32400904699349,32576103936973), powerIntervalFromScaled (470951086437/274106368000:ℚ) (32540450264517,32717049026313)⟩,⟨powerIntervalFromScaled (1446830053407706661/1000000000000000000:ℚ) (17126457100100,17139712792827), powerIntervalFromScaled (1487265183486235531/1000000000000000000:ℚ) (17828080273345,17842909151025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30713030503189,30871525907528), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192)⟩,⟨powerIntervalFromScaled (158850351757241471/125000000000000000:ℚ) (14177591061824,14184709523800), powerIntervalFromScaled (1308283505138423827/1000000000000000000:ℚ) (14790756558083,14799083882729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30222939352136,30376664110823), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (152724212369078971/125000000000000000:ℚ) (13388223103391,13393841828847), powerIntervalFromScaled (1259583573464823827/1000000000000000000:ℚ) (13995639143530,14002406163665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470951086437/274106368000:ℚ) (32540450264517,32717049026313), powerIntervalFromScaled (47187859229/27410636800:ℚ) (32680320500872,32858324825321)⟩,⟨powerIntervalFromScaled (181693098773841471/125000000000000000:ℚ) (17242357548240,17255870302083), powerIntervalFromScaled (1494179952751323827/1000000000000000000:ℚ) (17948945340478,17964049285453)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (203/256:ℚ) (6016872365421,6030845993573)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30966504858711,31127481882487)⟩,⟨powerIntervalFromScaled (1276180200296066363/1000000000000000000:ℚ) (14265061463882,14272350075892), powerIntervalFromScaled (1313840018392226737/1000000000000000000:ℚ) (14882348663780,14890859745118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30492046881852,30648386668139)⟩,⟨powerIntervalFromScaled (1227950699108766363/1000000000000000000:ℚ) (13486610556567,13492412631053), powerIntervalFromScaled (1265930496957426737/1000000000000000000:ℚ) (14098482079264,14105447325551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47187859229/27410636800:ℚ) (32680320500872,32858324825321), powerIntervalFromScaled (472806098143/274106368000:ℚ) (32820515523418,32999931457646)⟩,⟨powerIntervalFromScaled (1460249578237966363/1000000000000000000:ℚ) (17358330469506,17372101569038), powerIntervalFromScaled (1501084975908126737/1000000000000000000:ℚ) (18069895189801,18085275569282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6016872365421,6030845993573), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30966504858711,31127481882487), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161)⟩,⟨powerIntervalFromScaled (320385831214751909/250000000000000000:ℚ) (14352467670760,14359927079851), powerIntervalFromScaled (1319382381239939251/1000000000000000000:ℚ) (14973883891794,14982579427176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30492046881852,30648386668139), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (308524381793276909/250000000000000000:ℚ) (13585060422483,13591046997346), powerIntervalFromScaled (1272267434699239251/1000000000000000000:ℚ) (14201398366722,14208563062565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472806098143/274106368000:ℚ) (32820515523418,32999931457646), powerIntervalFromScaled (6966670647/4030976000:ℚ) (32961035446971,33141869046744)⟩,⟨powerIntervalFromScaled (366736097832426909/250000000000000000:ℚ) (17474373714641,17488404434215), powerIntervalFromScaled (1507980224898239251/1000000000000000000:ℚ) (18190927612105,18206585782830)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31221107272409,31384586634808)⟩,⟨powerIntervalFromScaled (80430759983606481/62500000000000000:ℚ) (14439807507985,14447438350537), powerIntervalFromScaled (1324910563697990491/1000000000000000000:ℚ) (15065359995383,15074240671143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970)⟩,⟨powerIntervalFromScaled (77514634836393981/62500000000000000:ℚ) (13683570563656,13689742780673), powerIntervalFromScaled (1278594359114190491/1000000000000000000:ℚ) (14304385810545,14311751169533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6966670647/4030976000:ℚ) (32961035446971,33141869046744), powerIntervalFromScaled (474661109849/274106368000:ℚ) (33101880386164,33284137715871)⟩,⟨powerIntervalFromScaled (92101825211237731/62500000000000000:ℚ) (17590485144226,17604776747989), powerIntervalFromScaled (1514865671804290491/1000000000000000000:ℚ) (18312040407955,18327977716202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31221107272409,31384586634808), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865)⟩,⟨powerIntervalFromScaled (646113338529368249/500000000000000000:ℚ) (14527078811883,14534881713636), powerIntervalFromScaled (332606133981951351/250000000000000000:ℚ) (15156774738594,15165841230075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (623180282051868249/500000000000000000:ℚ) (13782138853481,13788497844874), powerIntervalFromScaled (321227810691576351/250000000000000000:ℚ) (14407442226207,14415009452122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (474661109849/274106368000:ℚ) (33101880386164,33284137715871), powerIntervalFromScaled (237794307851/137053184000:ℚ) (33243050455446,33426737588090)⟩,⟨powerIntervalFromScaled (740151994217118249/500000000000000000:ℚ) (17706662628581,17721216370489), powerIntervalFromScaled (380435322212576351/250000000000000000:ℚ) (18433231387625,18449449169227)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31476838507216,31642840984615)⟩,⟨powerIntervalFromScaled (64877342454191623/50000000000000000:ℚ) (14614279429504,14622255005580), powerIntervalFromScaled (33398106705851873/25000000000000000:ℚ) (15248125896174,15257378867746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852)⟩,⟨powerIntervalFromScaled (62623836091741623/50000000000000000:ℚ) (13880763176128,13887310064573), powerIntervalFromScaled (32280451458944373/25000000000000000:ℚ) (14510565439887,14518335726720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (237794307851/137053184000:ℚ) (33243050455446,33426737588090), powerIntervalFromScaled (95303224311/54821273600:ℚ) (33384545769082,33569668786268)⟩,⟨powerIntervalFromScaled (74348436033511623/50000000000000000:ℚ) (17822904047685,17837721171515), powerIntervalFromScaled (38215176209984373/25000000000000000:ℚ) (18554498370992,18570997951345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31476838507216,31642840984615), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185)⟩,⟨powerIntervalFromScaled (81428290512998183/62500000000000000:ℚ) (14701407218523,14709556073455), powerIntervalFromScaled (1341409731063541031/1000000000000000000:ℚ) (15339411253480,15348851358567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (78661412825091933/62500000000000000:ℚ) (13979441426418,13986177325063), powerIntervalFromScaled (1297514778727541031/1000000000000000000:ℚ) (14613753288363,14621727820325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95303224311/54821273600:ℚ) (33384545769082,33569668786268), powerIntervalFromScaled (29840226713/17131648000:ℚ) (33526366441155,33712931433079)⟩,⟨powerIntervalFromScaled (93351460899660683/62500000000000000:ℚ) (17939207291073,17954289030435), powerIntervalFromScaled (1535462922952941031/1000000000000000000:ℚ) (18675839187461,18692621881536)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31733699323722,31902245749547)⟩,⟨powerIntervalFromScaled (1308144046957818179/1000000000000000000:ℚ) (14788460047154,14796782774904), powerIntervalFromScaled (673440447501589859/500000000000000000:ℚ) (15430628606395,15440256487497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015)⟩,⟨powerIntervalFromScaled (1264678188956618179/1000000000000000000:ℚ) (14078171509717,14085097522192), powerIntervalFromScaled (651900688424989859/500000000000000000:ℚ) (14717003618897,14725183570427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29840226713/17131648000:ℚ) (33526366441155,33712931433079), powerIntervalFromScaled (478371133261/274106368000:ℚ) (33668512585567,33856525651005)⟩,⟨powerIntervalFromScaled (1500267924042318179/1000000000000000000:ℚ) (18055570257747,18070917836101), powerIntervalFromScaled (771154442574489859/500000000000000000:ℚ) (18797251675861,18814318788218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31733699323722,31902245749547), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521)⟩,⟨powerIntervalFromScaled (164177627248982947/125000000000000000:ℚ) (14875435794085,14883932978075), powerIntervalFromScaled (84521108173731973/62500000000000000:ℚ) (15521775761256,15531592049971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (158845430997495447/125000000000000000:ℚ) (14176951341833,14184068562264), powerIntervalFromScaled (81879864114606973/62500000000000000:ℚ) (14820314289129,14828700824914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (478371133261/274106368000:ℚ) (33668512585567,33856525651005), powerIntervalFromScaled (239649319557/137053184000:ℚ) (33810984316036,34000451562332)⟩,⟨powerIntervalFromScaled (188362793022045447/125000000000000000:ℚ) (18171990856105,18187605486770), powerIntervalFromScaled (96821556735050723/62500000000000000:ℚ) (18918733684368,18936086509165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31991690480192,32162801744772)⟩,⟨powerIntervalFromScaled (263736706819520499/200000000000000000:ℚ) (14962332348372,14971004561505), powerIntervalFromScaled (1357780209257610239/1000000000000000000:ℚ) (15612850534760,15622855851811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401)⟩,⟨powerIntervalFromScaled (255367671455160499/200000000000000000:ℚ) (14275778848898,14283088361923), powerIntervalFromScaled (1316344098920510239/1000000000000000000:ℚ) (14923683166980,14932277441959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239649319557/137053184000:ℚ) (33810984316036,34000451562332), powerIntervalFromScaled (480226144967/274106368000:ℚ) (33953781746103,34144709289157)⟩,⟨powerIntervalFromScaled (302705321897040499/200000000000000000:ℚ) (18288467003833,18304349890005), powerIntervalFromScaled (1555970963696110239/1000000000000000000:ℚ) (19040283070419,19057922891427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31991690480192,32162801744772), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812)⟩,⟨powerIntervalFromScaled (661965784095647933/500000000000000000:ℚ) (15049147609376,15057995414061), powerIntervalFromScaled (85200518839871827/62500000000000000:ℚ) (15703850753890,15714045709144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (641451445985997933/500000000000000000:ℚ) (14374651967265,14382154848044), powerIntervalFromScaled (82662510592721827/62500000000000000:ℚ) (15027108130535,15035911289913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (480226144967/274106368000:ℚ) (33953781746103,34144709289157), powerIntervalFromScaled (24057682541/13705318400:ℚ) (34096904989125,34289298953385)⟩,⟨powerIntervalFromScaled (760070347391197933/500000000000000000:ℚ) (18404996627835,18421148962596), powerIntervalFromScaled (97674189124703077/62500000000000000:ℚ) (19161897700626,19179825791239)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812), powerIntervalFromScaled (117255890023/68526592000:ℚ) (32250812732582,32424509783003)⟩,⟨powerIntervalFromScaled (1329165093316693559/1000000000000000000:ℚ) (15135879486676,15144903434856), powerIntervalFromScaled (342155494614478127/250000000000000000:ℚ) (15794774255848,15805159448343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693)⟩,⟨powerIntervalFromScaled (1288957027319493559/1000000000000000000:ℚ) (14473568643413,14481265957644), powerIntervalFromScaled (332211502756728127/250000000000000000:ℚ) (15130587067952,15139600247218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/13705318400:ℚ) (34096904989125,34289298953385), powerIntervalFromScaled (482081156673/274106368000:ℚ) (34240354158284,34434220676729)⟩,⟨powerIntervalFromScaled (1526744575005193559/1000000000000000000:ℚ) (18521577664143,18538000630477), powerIntervalFromScaled (392398266957628127/250000000000000000:ℚ) (19283575450700,19301793073948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (32250812732582,32424509783003), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553)⟩,⟨powerIntervalFromScaled (4169950258260719/3125000000000000:ℚ) (15222525899991,15231726533163), powerIntervalFromScaled (1374021211588251877/1000000000000000000:ℚ) (15885618887954,15896194905923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (4046877308406969/3125000000000000:ℚ) (14572526833833,14580419637765), powerIntervalFromScaled (1335081597183451877/1000000000000000000:ℚ) (15234117877354,15243342202286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (482081156673/274106368000:ℚ) (34240354158284,34434220676729), powerIntervalFromScaled (241504331263/137053184000:ℚ) (34384129366578,34579474580715)⟩,⟨powerIntervalFromScaled (2395840976896297/1562500000000000:ℚ) (18638208057840,18654902828648), powerIntervalFromScaled (1576389062504451877/1000000000000000000:ℚ) (19405314205361,19423822613924)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553), powerIntervalFromScaled (353066973943/205579776000:ℚ) (32511066834551,32687370674520)⟩,⟨powerIntervalFromScaled (334897127366633797/250000000000000000:ℚ) (15309084779110,15318462628353), powerIntervalFromScaled (689702986116617961/500000000000000000:ℚ) (15976382507595,15987149928488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334)⟩,⟨powerIntervalFromScaled (325258500394233797/250000000000000000:ℚ) (14671524504940,14679613845387), powerIntervalFromScaled (670653450857317961/500000000000000000:ℚ) (15337698466741,15347135053423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241504331263/137053184000:ℚ) (34384129366578,34579474580715), powerIntervalFromScaled (483936168379/274106368000:ℚ) (34528230726832,34725060786677)⟩,⟨powerIntervalFromScaled (384980405147208797/250000000000000000:ℚ) (18754885762972,18771853501085), powerIntervalFromScaled (791587491724467961/500000000000000000:ℚ) (19527111858268,19545912294483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (32511066834551,32687370674520), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809)⟩,⟨powerIntervalFromScaled (33619458680108559/25000000000000000:ℚ) (15395554063800,15405109649802), powerIntervalFromScaled (692388115964216463/500000000000000000:ℚ) (16067062982131,16078022372640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32676419789776059/25000000000000000:ℚ) (14770559632964,14778846547319), powerIntervalFromScaled (673760949254116463/500000000000000000:ℚ) (15441326753880,15450976708712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (483936168379/274106368000:ℚ) (34528230726832,34725060786677), powerIntervalFromScaled (60607959279/34263296000:ℚ) (34672658351691,34870979415762)⟩,⟨powerIntervalFromScaled (38662368410811059/25000000000000000:ℚ) (18871608742476,18888850600666), powerIntervalFromScaled (794975402111866463/500000000000000000:ℚ) (19648966311932,19668060007812)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32772453537481,32951385227178)⟩,⟨powerIntervalFromScaled (269990713879727543/200000000000000000:ℚ) (15481931703757,15491665536838), powerIntervalFromScaled (695065981170317129/500000000000000000:ℚ) (16157658188841,16168810104923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553)⟩,⟨powerIntervalFromScaled (262613816892487543/200000000000000000:ℚ) (14869630203864,14878115720112), powerIntervalFromScaled (676863280789067129/500000000000000000:ℚ) (15545000666224,15554865085937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60607959279/34263296000:ℚ) (34672658351691,34870979415762), powerIntervalFromScaled (97158236017/54821273600:ℚ) (34817412353622,35017230588928)⟩,⟨powerIntervalFromScaled (310611509633087543/200000000000000000:ℚ) (18988374968100,19005892089099), powerIntervalFromScaled (798358249257817129/500000000000000000:ℚ) (19770875477646,19790263654889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32772453537481,32951385227178), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32903571848492,33083825378232)⟩,⟨powerIntervalFromScaled (135511414971245571/100000000000000000:ℚ) (15568215658512,15578128238648), powerIntervalFromScaled (1395473135265450069/1000000000000000000:ℚ) (16248166014829,16259511001732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (131907085603805571/100000000000000000:ℚ) (14968734213228,14977419349964), powerIntervalFromScaled (1359920865062450069/1000000000000000000:ℚ) (15648718140805,15658798112473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97158236017/54821273600:ℚ) (34817412353622,35017230588928), powerIntervalFromScaled (243359342969/137053184000:ℚ) (34962492844919,35163814426947)⟩,⟨powerIntervalFromScaled (155961003132655571/100000000000000000:ℚ) (19105182420322,19122975936831), powerIntervalFromScaled (1603472040136950069/1000000000000000000:ℚ) (19892837275405,19912521145406)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32903571848492,33083825378232), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079)⟩,⟨powerIntervalFromScaled (1352251105753390071/1000000000000000000:ℚ) (15520327523598,15530140812662), powerIntervalFromScaled (176762686399057277/125000000000000000:ℚ) (16565066129014,16577092824607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1317053126104590071/1000000000000000000:ℚ) (14935393505323,14944011379617), powerIntervalFromScaled (172533510644832277/125000000000000000:ℚ) (15990929025010,16001727190891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243359342969/137053184000:ℚ) (34962492844919,35163814426947), powerIntervalFromScaled (122143424411/68526592000:ℚ) (35253633743896,35457980579697)⟩,⟨powerIntervalFromScaled (1558143205396090071/1000000000000000000:ℚ) (19079014630985,19096746138295), powerIntervalFromScaled (203117794494282277/125000000000000000:ℚ) (20282010346709,20302644930459)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33430880334553,33616474156226)⟩,⟨powerIntervalFromScaled (681206320627318967/500000000000000000:ℚ) (15690501399954,15700668488407), powerIntervalFromScaled (1424768591082962883/1000000000000000000:ℚ) (16747393478764,16759816363215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (664458833320718967/500000000000000000:ℚ) (15131775524374,15140791121656), powerIntervalFromScaled (1392670868811862883/1000000000000000000:ℚ) (16200660980836,16211904539402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122143424411/68526592000:ℚ) (35253633743896,35457980579697), powerIntervalFromScaled (9808574187/5482127360:ℚ) (35546081943458,35753478836460)⟩,⟨powerIntervalFromScaled (785555064984468967/500000000000000000:ℚ) (19310730227385,19329012616815), powerIntervalFromScaled (1638469059106362883/1000000000000000000:ℚ) (20528407080346,20549649166921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33430880334553,33616474156226), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183)⟩,⟨powerIntervalFromScaled (1372515052557593181/1000000000000000000:ℚ) (15860260632323,15870783308008), powerIntervalFromScaled (717688527458265059/500000000000000000:ℚ) (16929337847014,16942158939782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1340739600069793181/1000000000000000000:ℚ) (15328250231341,15337667414416), powerIntervalFromScaled (702515927283265059/500000000000000000:ℚ) (16410536452065,16422229624886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9808574187/5482127360:ℚ) (35546081943458,35753478836460), powerIntervalFromScaled (15383866283/8565824000:ℚ) (35839838335656,36050310156731)⟩,⟨powerIntervalFromScaled (1584035213448093181/1000000000000000000:ℚ) (19542568819397,19561406394379), powerIntervalFromScaled (825977392785665059/500000000000000000:ℚ) (20774983788580,20796838089727)⟩⟩])

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183), powerIntervalFromScaled (1440852581/822319104:ℚ) (33962729670653,34153748811111)⟩,⟨powerIntervalFromScaled (1382558135194318233/1000000000000000000:ℚ) (16029589413897,16040469383603), powerIntervalFromScaled (361481665618457311/250000000000000000:ℚ) (17110882733857,17124103969441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1352518739190218233/1000000000000000000:ℚ) (15524802081158,15534624638744), powerIntervalFromScaled (354337710172857311/250000000000000000:ℚ) (16620539335754,16632686267406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/8565824000:ℚ) (35839838335656,36050310156731), powerIntervalFromScaled (247069366381/137053184000:ℚ) (36134903809781,36348475497068)⟩,⟨powerIntervalFromScaled (1596918266218318233/1000000000000000000:ℚ) (19774514702036,19793911686806), powerIntervalFromScaled (416349832767382311/250000000000000000:ℚ) (21021724191497,21044195336814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33962729670653,34153748811111), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838)⟩,⟨powerIntervalFromScaled (1392541686509928271/1000000000000000000:ℚ) (16198472087333,16209710977210), powerIntervalFromScaled (58256687819322771/40000000000000000:ℚ) (17292011788577,17305635016912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1364254898544728271/1000000000000000000:ℚ) (15721415672546,15731647319510), powerIntervalFromScaled (57185105093086771/40000000000000000:ℚ) (16830653671802,16843258430080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247069366381/137053184000:ℚ) (36134903809781,36348475497068), powerIntervalFromScaled (123998436117/68526592000:ℚ) (36431279252378,36647975811117)⟩,⟨powerIntervalFromScaled (1609759100422728271/1000000000000000000:ℚ) (20006552301544,20026512841379), powerIntervalFromScaled (67152099728438771/40000000000000000:ℚ) (21268612139883,21291704677028)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34499125778516,34695655710871)⟩,⟨powerIntervalFromScaled (28049310112616743/20000000000000000:ℚ) (16366893142724,16378492498702), powerIntervalFromScaled (733424218793120263/500000000000000000:ℚ) (17472708807663,17486735794520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27518957887704743/20000000000000000:ℚ) (15918075745410,15928720123003), powerIntervalFromScaled (720931008226720263/500000000000000000:ℚ) (17040863640412,17053930216544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123998436117/68526592000:ℚ) (36431279252378,36647975811117), powerIntervalFromScaled (248924378087/137053184000:ℚ) (36728965547269,36948812049624)⟩,⟨powerIntervalFromScaled (32451150598620743/20000000000000000:ℚ) (20238666173238,20259194334686), powerIntervalFromScaled (846082035730770263/500000000000000000:ℚ) (21515631613118,21539350008023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34499125778516,34695655710871), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415)⟩,⟨powerIntervalFromScaled (1412329393434756541/1000000000000000000:ℚ) (16534837215644,16546798503853), powerIntervalFromScaled (369305043576655017/250000000000000000:ℚ) (17652957732883,17667390160270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1387597544644256541/1000000000000000000:ℚ) (16114767178334,16125827854432), powerIntervalFromScaled (363513452964105017/250000000000000000:ℚ) (17251153559634,17264685868503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248924378087/137053184000:ℚ) (36728965547269,36948812049624), powerIntervalFromScaled (12492594197/6852659200:ℚ) (37027963575569,37250985160463)⟩,⟨powerIntervalFromScaled (1635313370310056541/1000000000000000000:ℚ) (20470840999445,20491940770563), powerIntervalFromScaled (426370966777855017/250000000000000000:ℚ) (21762766717158,21787115354238)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415), powerIntervalFromScaled (60901726791/34263296000:ℚ) (35040074544940,35242201186385)⟩,⟨powerIntervalFromScaled (1422133152521222763/1000000000000000000:ℚ) (16702289085246,16714613692438), powerIntervalFromScaled (1487532193016253797/1000000000000000000:ℚ) (17832742649408,17847582115974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196)⟩,⟨powerIntervalFromScaled (1399203668906122763/1000000000000000000:ℚ) (16311474986158,16322955455502), powerIntervalFromScaled (1466202819097353797/1000000000000000000:ℚ) (17461507882992,17475509763353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12492594197/6852659200:ℚ) (37027963575569,37250985160463), powerIntervalFromScaled (250779389793/137053184000:ℚ) (37328274215704,37554496088649)⟩,⟨powerIntervalFromScaled (1648026438794622763/1000000000000000000:ℚ) (20703061587499,20724736878088), powerIntervalFromScaled (1718761683242653797/1000000000000000000:ℚ) (22010001682538,22034984864913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (35040074544940,35242201186385), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422)⟩,⟨powerIntervalFromScaled (1431876587182098077/1000000000000000000:ℚ) (16869233672416,16881922906390), powerIntervalFromScaled (187223035363219447/125000000000000000:ℚ) (18012047784015,18027295805459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1410766088377898077/1000000000000000000:ℚ) (16508184317626,16520088002064), powerIntervalFromScaled (184788605685381947/125000000000000000:ℚ) (17671911197204,17686386411909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250779389793/137053184000:ℚ) (37328274215704,37554496088649), powerIntervalFromScaled (125853447823/68526592000:ℚ) (37629898343433,37859345776362)⟩,⟨powerIntervalFromScaled (1660696554258498077/1000000000000000000:ℚ) (20935312867778,20957567509623), powerIntervalFromScaled (216499665587469447/125000000000000000:ℚ) (22257320862491,22282942812199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422), powerIntervalFromScaled (10823793191/6046464000:ℚ) (35585581822249,35793391531910)⟩,⟨powerIntervalFromScaled (1441559503374089053/1000000000000000000:ℚ) (17035656037991,17048711128021), powerIntervalFromScaled (753988117476708497/500000000000000000:ℚ) (18190857503328,18206515512803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725)⟩,⟨powerIntervalFromScaled (1422284625862689053/1000000000000000000:ℚ) (16704880453120,16717210701855), powerIntervalFromScaled (745185850017458497/500000000000000000:ℚ) (17882348219942,17897300456164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/68526592000:ℚ) (37629898343433,37859345776362), powerIntervalFromScaled (14860847147/8061952000:ℚ) (37932836831860,38165535162961)⟩,⟨powerIntervalFromScaled (1673323537187589053/1000000000000000000:ℚ) (21167579891833,21190417638944), powerIntervalFromScaled (872595299029258497/500000000000000000:ℚ) (22504708731059,22530973589280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (35585581822249,35793391531910), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983)⟩,⟨powerIntervalFromScaled (145118170869072663/100000000000000000:ℚ) (17201541381025,17214963478284), powerIntervalFromScaled (75905392094750433/50000000000000000:ℚ) (18369156312095,18385225660625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (143375910573202663/100000000000000000:ℚ) (16901548802463,16914308892294), powerIntervalFromScaled (75119559673030433/50000000000000000:ℚ) (18092803797691,18108236667150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14860847147/8061952000:ℚ) (37932836831860,38165535162961), powerIntervalFromScaled (31695238419/17131648000:ℚ) (38237090551456,38473065185007)⟩,⟨powerIntervalFromScaled (168590720965182663/100000000000000000:ℚ) (21399847830533,21423272359385), powerIntervalFromScaled (87917065579870433/50000000000000000:ℚ) (22752149881306,22779061708577)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983), powerIntervalFromScaled (185303788121/102789888000:ℚ) (36135653428735,36349233005549)⟩,⟨powerIntervalFromScaled (365185753083924851/250000000000000000:ℚ) (17366875037106,17380665215101), powerIntervalFromScaled (764089449098148209/500000000000000000:ℚ) (18546928851568,18563410808458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842)⟩,⟨powerIntervalFromScaled (361297338475024851/250000000000000000:ℚ) (17098174902789,17111368038364), powerIntervalFromScaled (757183569062798209/500000000000000000:ℚ) (18303262903664,18319179942859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31695238419/17131648000:ℚ) (38237090551456,38473065185007), powerIntervalFromScaled (50897882641/27410636800:ℚ) (38542660370075,38781936776281)⟩,⟨powerIntervalFromScaled (424611848819849851/250000000000000000:ℚ) (21632101972295,21656116882073), powerIntervalFromScaled (885724637634748209/500000000000000000:ℚ) (22999629023568,23027191800015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (36135653428735,36349233005549), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296)⟩,⟨powerIntervalFromScaled (735121612548306227/500000000000000000:ℚ) (17531642476728,17545801731729), powerIntervalFromScaled (192273650002941503/125000000000000000:ℚ) (18724159897869,18741055651123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (728287598898756227/500000000000000000:ℚ) (17294744416479,17308373730541), powerIntervalFromScaled (190787418503216503/125000000000000000:ℚ) (18513710635786,18530115306225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50897882641/27410636800:ℚ) (38542660370075,38781936776281), powerIntervalFromScaled (127708459529/68526592000:ℚ) (38849547152972,39092150867799)⟩,⟨powerIntervalFromScaled (855471959615306227/500000000000000000:ℚ) (21864327721346,21888936534189), powerIntervalFromScaled (223064287584229003/125000000000000000:ℚ) (23247130983741,23275348609297)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094)⟩,⟨powerIntervalFromScaled (365317595104779879/250000000000000000:ℚ) (17376008680810,17389819259266), powerIntervalFromScaled (1576338330555348127/1000000000000000000:ℚ) (19404404538882,19422910770523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (362376171861579879/250000000000000000:ℚ) (17172593546767,17185951432716), powerIntervalFromScaled (1568343424797648127/1000000000000000000:ℚ) (19261216363527,19279380700046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127708459529/68526592000:ℚ) (38849547152972,39092150867799), powerIntervalFromScaled (64317982691/34263296000:ℚ) (39467275059728,39716610261932)⟩,⟨powerIntervalFromScaled (426246207318079879/250000000000000000:ℚ) (21753491640227,21777816550711), powerIntervalFromScaled (1828826388439148127/1000000000000000000:ℚ) (24092725948294,24123209300474)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37530839265696,37759226123094)⟩,⟨powerIntervalFromScaled (739805661828900849/500000000000000000:ℚ) (17694595357407,17709121819962), powerIntervalFromScaled (1596286758423171391/1000000000000000000:ℚ) (19763125082578,19782494505796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (735850237441700849/500000000000000000:ℚ) (17556959476417,17571175639511), powerIntervalFromScaled (1592255089949771391/1000000000000000000:ℚ) (19690460049865,19709653855142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/34263296000:ℚ) (39467275059728,39716610261932), powerIntervalFromScaled (25912694247/13705318400:ℚ) (40090281142430,40346450760978)⟩,⟨powerIntervalFromScaled (864702834783850849/500000000000000000:ℚ) (22208825410155,22234321793836), powerIntervalFromScaled (1855009222211571391/1000000000000000000:ℚ) (24596795280694,24628649716625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37530839265696,37759226123094), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (748851963284687231/500000000000000000:ℚ) (18010640197174,18025885001316), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (746857466014787231/500000000000000000:ℚ) (17940809095018,17955894486440), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25912694247/13705318400:ℚ) (40090281142430,40346450760978), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (876824057121387231/500000000000000000:ℚ) (22663746315191,22690426551473), powerIntervalFromScaled (1881017720740288829/1000000000000000000:ℚ) (25100735231124,25133975289229)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T8Pack4Fast.wy smallRowParametersB8T8Pack4Fast.wz smallRowParametersB8T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5320785273129/8000000000000:ℚ),(5068833273129/8000000000000:ℚ),(101379/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (371798021/2141456000:ℚ) (216132183551,219949744549)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (216132183551,219949744549), powerIntervalFromScaled (3714001811/12848736000:ℚ) (660009116918,668251769745)⟩,⟨powerIntervalFromScaled (229275185754010057/500000000000000000:ℚ) (3206712378039,3211953609373), powerIntervalFromScaled (703204890454897333/1000000000000000000:ℚ) (5983233569559,5987647953884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871)⟩,⟨powerIntervalFromScaled (219594656497710057/500000000000000000:ℚ) (3011137270128,3016331385368), powerIntervalFromScaled (689749806482997333/1000000000000000000:ℚ) (5816971052450,5821498338643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (660009116918,668251769745), powerIntervalFromScaled (2970405769/8565824000:ℚ) (983336423431,993806103574)⟩,⟨powerIntervalFromScaled (311769764587008537/500000000000000000:ℚ) (5020707305829,5025677081008), powerIntervalFromScaled (74183046556153311/100000000000000000:ℚ) (6468616319137,6472663817338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748)⟩,⟨powerIntervalFromScaled (301155264778308537/500000000000000000:ℚ) (4773321257105,4778392837652), powerIntervalFromScaled (72260881264323311/100000000000000000:ℚ) (6225582255965,6229820245047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/8565824000:ℚ) (983336423431,993806103574), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (666969814713195661/1000000000000000000:ℚ) (5538867045587,5543567835362), powerIntervalFromScaled (782221481189302759/1000000000000000000:ℚ) (6988732625165,6992329030117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (761110097725502759/1000000000000000000:ℚ) (6715302729040,6719143475312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (7424025223/17131648000:ℚ) (1602065428711,1615518165795)⟩,⟨powerIntervalFromScaled (89660543493574271/125000000000000000:ℚ) (6158780521007,6163068506449), powerIntervalFromScaled (193841377015614257/250000000000000000:ℚ) (6899559680662,6903237488206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275)⟩,⟨powerIntervalFromScaled (86834195237574271/125000000000000000:ℚ) (5877642167152,5882129034197), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (7424025223/17131648000:ℚ) (1602065428711,1615518165795), powerIntervalFromScaled (698684981/1511616000:ℚ) (1845013046011,1859306733540)⟩,⟨powerIntervalFromScaled (362783140121199461/500000000000000000:ℚ) (6262784961745,6266994660647), powerIntervalFromScaled (391505469761715701/500000000000000000:ℚ) (6999023896481,7002610801464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (351447863835349461/500000000000000000:ℚ) (5979396778829,5983813844005), powerIntervalFromScaled (380239332862665701/500000000000000000:ℚ) (6707177555077,6711025320920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1845013046011,1859306733540), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2106704374658,2121740005684)⟩,⟨powerIntervalFromScaled (145902433248247449/200000000000000000:ℚ) (6312529615202,6316700991483), powerIntervalFromScaled (49147010488592401/62500000000000000:ℚ) (7042632375080,7046178784163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (134369957321127449/200000000000000000:ℚ) (5598081801100,5602747293790), powerIntervalFromScaled (45786538801398651/62500000000000000:ℚ) (6351348761941,6355489841522)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2106704374658,2121740005684), powerIntervalFromScaled (51960219763/102789888000:ℚ) (2244647165020,2260012693030)⟩,⟨powerIntervalFromScaled (185858264660321751/250000000000000000:ℚ) (6489010941431,6493041851464), powerIntervalFromScaled (773091922215456399/1000000000000000000:ℚ) (6870067658755,6873772025647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331)⟩,⟨powerIntervalFromScaled (180266209127796751/250000000000000000:ℚ) (6206187917737,6210440528551), powerIntervalFromScaled (750621680902356399/1000000000000000000:ℚ) (6580741356192,6584696523475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693)⟩,⟨powerIntervalFromScaled (170969283618746751/250000000000000000:ℚ) (5744866703694,5749440844214), powerIntervalFromScaled (715542536712856399/1000000000000000000:ℚ) (6136976678833,6141280758402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (51960219763/102789888000:ℚ) (2244647165020,2260012693030), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2387356461015,2403022458152)⟩,⟨powerIntervalFromScaled (371050402403545613/500000000000000000:ℚ) (6472055244472,6476099952047), powerIntervalFromScaled (12056349985045577/15625000000000000:ℚ) (6850819533981,6854541137066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (359969995929945613/500000000000000000:ℚ) (6192070400746,6196333600329), powerIntervalFromScaled (11707553733014327/15625000000000000:ℚ) (6563634062320,6567603495207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (340321048773745613/500000000000000000:ℚ) (5705268098425,5709867419218), powerIntervalFromScaled (11127358136483077/15625000000000000:ℚ) (6094590573240,6098925620952)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2387356461015,2403022458152), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2687176243347,2703348929360)⟩,⟨powerIntervalFromScaled (144887782859598207/200000000000000000:ℚ) (6248595330606,6252815857287), powerIntervalFromScaled (780171297366757037/1000000000000000000:ℚ) (6962028961989,6965649915867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (140571163748218207/200000000000000000:ℚ) (5978901555016,5983318965958), powerIntervalFromScaled (758049423525857037/1000000000000000000:ℚ) (6675947286093,6679821901058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (131829543259778207/200000000000000000:ℚ) (5444366045279,5449121279886), powerIntervalFromScaled (718799908585257037/1000000000000000000:ℚ) (6177771950284,6182045827269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2687176243347,2703348929360), powerIntervalFromScaled (14844072047/25697472000:ℚ) (3006361547328,3022905574359)⟩,⟨powerIntervalFromScaled (715448532043533409/1000000000000000000:ℚ) (6135800628302,6140105572796), powerIntervalFromScaled (770682424471816351/1000000000000000000:ℚ) (6838856040107,6842588317105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (694663430028933409/1000000000000000000:ℚ) (5877517117863,5882004069144), powerIntervalFromScaled (749126190258716351/1000000000000000000:ℚ) (6561624808122,6565595912311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (3006361547328,3022905574359), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (333162785537420491/500000000000000000:ℚ) (5531064446653,5535769819915), powerIntervalFromScaled (772893883605285881/1000000000000000000:ℚ) (6867500664737,6871207334780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (323905559284370491/500000000000000000:ℚ) (5308316840584,5313146312325), powerIntervalFromScaled (752124510811885881/1000000000000000000:ℚ) (6599969328338,6603908385454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (378666027559212769/500000000000000000:ℚ) (6666733588364,6670616084483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (369407381038912769/500000000000000000:ℚ) (6430293224400,6434371643281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (679349143515385881/1000000000000000000:ℚ) (5689465749831,5694075009197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (592609084025285881/1000000000000000000:ℚ) (4661584721842,4666696306663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (859600263119485881/1000000000000000000:ℚ) (8019685508910,8022227239252)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (11869687879/8565824000:ℚ) (20362961113624,20429495096882)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (668124633220602759/1000000000000000000:ℚ) (5552862000434,5557554529636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045)⟩,⟨powerIntervalFromScaled (320424067091595661/1000000000000000000:ℚ) (1901049985274,1905587258197), powerIntervalFromScaled (565578313736902759/1000000000000000000:ℚ) (4354690684958,4359892076643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (11869687879/8565824000:ℚ) (20362961113624,20429495096882), powerIntervalFromScaled (1090949333/755808000:ℚ) (22257529139855,22339367959429)⟩,⟨powerIntervalFromScaled (251918125446908537/500000000000000000:ℚ) (3678958777411,3684245008098), powerIntervalFromScaled (78638817319623311/100000000000000000:ℚ) (7043102767702,7046648737851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (201039381055108537/500000000000000000:ℚ) (2647295857915,2652352775314), powerIntervalFromScaled (66688956150893311/100000000000000000:ℚ) (5537894889985,5542596251695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (345866037217658537/500000000000000000:ℚ) (5841372990718,5845884128953), powerIntervalFromScaled (98503516498643311/100000000000000000:ℚ) (9782456904644,9782765860299)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22257529139855,22339367959429), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24243644849517,24342328779371)⟩,⟨powerIntervalFromScaled (599816455176474001/1000000000000000000:ℚ) (4744516297739,4749598553878), powerIntervalFromScaled (903670986747097333/1000000000000000000:ℚ) (8626439791539,8628270180391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (481284534853774001/1000000000000000000:ℚ) (3441237983796,3446513200883), powerIntervalFromScaled (766062666972097333/1000000000000000000:ℚ) (6779138809235,6782923916333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (796793118394874001/1000000000000000000:ℚ) (7179451251846,7182868104315), powerIntervalFromScaled (1111620655594497333/1000000000000000000:ℚ) (11666520823615,11669106966637)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24243644849517,24342328779371), powerIntervalFromScaled (78634195699/51394944000:ℚ) (25271236551372,25378935588078)⟩,⟨powerIntervalFromScaled (186932173634979767/250000000000000000:ℚ) (6543776724054,6547762635544), powerIntervalFromScaled (228455125909130251/250000000000000000:ℚ) (8768134069625,8769789359690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572)⟩,⟨powerIntervalFromScaled (152821522514804767/250000000000000000:ℚ) (4877435534059,4882466458257), powerIntervalFromScaled (191679965396480251/250000000000000000:ℚ) (6787623974036,6791401620400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (78634195699/51394944000:ℚ) (25271236551372,25378935588078), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (398559601809860057/500000000000000000:ℚ) (7183737607306,7187150340136), powerIntervalFromScaled (969081443114442107/1000000000000000000:ℚ) (9552202571431,9552830974691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (325645982353410057/500000000000000000:ℚ) (5349974826437,5354782092609), powerIntervalFromScaled (812195051443242107/1000000000000000000:ℚ) (7382783410323,7386000834199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (503918565422310057/500000000000000000:ℚ) (10114361266522,10114526653850), powerIntervalFromScaled (1186400737730842107/1000000000000000000:ℚ) (12827057105406,12831650222868)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27395883412231,27522826987744)⟩,⟨powerIntervalFromScaled (423066350741267077/500000000000000000:ℚ) (7837063743798,7839806901823), powerIntervalFromScaled (1024008507935901391/1000000000000000000:ℚ) (10351621624671,10352136049329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (345316488104267077/500000000000000000:ℚ) (5827839001856,5832359114301), powerIntervalFromScaled (857041633233201391/1000000000000000000:ℚ) (7984888481685,7987469056561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (530731030220817077/500000000000000000:ℚ) (10907695451629,10909058307800), powerIntervalFromScaled (1246037097443801391/1000000000000000000:ℚ) (13776929026759,13783278120707)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27395883412231,27522826987744), powerIntervalFromScaled (54894819941/34263296000:ℚ) (27941573182166,28073585064373)⟩,⟨powerIntervalFromScaled (231120295052751909/250000000000000000:ℚ) (8917743765132,8919210611690), powerIntervalFromScaled (1022918787292235531/1000000000000000000:ℚ) (10335579532007,10336070108008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962)⟩,⟨powerIntervalFromScaled (189754975608076909/250000000000000000:ℚ) (6688418237239,6692282155827), powerIntervalFromScaled (850800744251135531/1000000000000000000:ℚ) (7900213109523,7902887298501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (286109271868976909/250000000000000000:ℚ) (12171559497604,12174999513319), powerIntervalFromScaled (1247308040505135531/1000000000000000000:ℚ) (13797402674028,13803790679418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (54894819941/34263296000:ℚ) (27941573182166,28073585064373), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28493093255167,28630277730852)⟩,⟨powerIntervalFromScaled (59332882231435683/62500000000000000:ℚ) (9269483444257,9270493176270), powerIntervalFromScaled (1049479673302390491/1000000000000000000:ℚ) (10728801611352,10729886962268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (48673455525341933/62500000000000000:ℚ) (6943864340223,6947501909070), powerIntervalFromScaled (872136299233690491/1000000000000000000:ℚ) (8190859626751,8193207137293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (73225056016248183/62500000000000000:ℚ) (12594645523282,12598824147445), powerIntervalFromScaled (1276233562628490491/1000000000000000000:ℚ) (14265930318599,14273220624615)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28493093255167,28630277730852), powerIntervalFromScaled (167650887193/102789888000:ℚ) (29050453048430,29192915105813)⟩,⟨powerIntervalFromScaled (487035922844397933/500000000000000000:ℚ) (9624041794077,9624571375158), powerIntervalFromScaled (537973915314889859/500000000000000000:ℚ) (11125198035520,11126903973517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032)⟩,⟨powerIntervalFromScaled (399179378415697933/500000000000000000:ℚ) (7200038741217,7203435773448), powerIntervalFromScaled (446652402975839859/500000000000000000:ℚ) (8482472397779,8484477275341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (599334598045247933/500000000000000000:ℚ) (13020723562100,13025666711538), powerIntervalFromScaled (652535150113239859/500000000000000000:ℚ) (14737871886705,14746093483298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (167650887193/102789888000:ℚ) (29050453048430,29192915105813), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29613661910471,29761507234985)⟩,⟨powerIntervalFromScaled (24967924214806059/25000000000000000:ℚ) (9981289729577,9981316570826), powerIntervalFromScaled (275580430914028127/250000000000000000:ℚ) (11524636997878,11526988865649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (20444219008711059/25000000000000000:ℚ) (7456804740660,7459947557904), powerIntervalFromScaled (228576143308803127/250000000000000000:ℚ) (8774910133244,8776556967083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (30641013969483559/25000000000000000:ℚ) (13449668576091,13455401686046), powerIntervalFromScaled (333454172468928127/250000000000000000:ℚ) (15213098453712,15222279828385)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29613661910471,29761507234985), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30182729122230,30336064092368)⟩,⟨powerIntervalFromScaled (1023260111951290071/1000000000000000000:ℚ) (10340603432092,10341101472920), powerIntervalFromScaled (564299924429817129/500000000000000000:ℚ) (11926989852927,11930012524238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (837003781970590071/1000000000000000000:ℚ) (7714029278334,7716904707703), powerIntervalFromScaled (467566971662917129/500000000000000000:ℚ) (9068035021976,9069308942355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1252513585673890071/1000000000000000000:ℚ) (13881358281306,13887906306605), powerIntervalFromScaled (681235600341567129/500000000000000000:ℚ) (15691483771595,15701652910193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30182729122230,30336064092368), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30757663898147,30916595581359)⟩,⟨powerIntervalFromScaled (1047699931325293181/1000000000000000000:ℚ) (10702309744567,10703354364020), powerIntervalFromScaled (1154780733596262883/1000000000000000000:ℚ) (12332130942691,12335848823075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (856062333970993181/1000000000000000000:ℚ) (7971582738625,7974178109502), powerIntervalFromScaled (955791290634962883/1000000000000000000:ℚ) (9361712553873,9362599229086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1279286906554293181/1000000000000000000:ℚ) (14315673010677,14323060427007), powerIntervalFromScaled (1391032333057562883/1000000000000000000:ℚ) (16172904140071,16184088527680)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30757663898147,30916595581359), powerIntervalFromScaled (345684270181/205579776000:ℚ) (31047334484250,31209104888487)⟩,⟨powerIntervalFromScaled (1088700822467418233/1000000000000000000:ℚ) (11317793628886,11319808477876), powerIntervalFromScaled (287865567552857311/250000000000000000:ℚ) (12280544329287,12284172610144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580)⟩,⟨powerIntervalFromScaled (891608670031218233/1000000000000000000:ℚ) (8458988789508,8461021798368), powerIntervalFromScaled (237420741930182311/250000000000000000:ℚ) (9274566634065,9275569617971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1322624891795918233/1000000000000000000:ℚ) (15027517282224,15036321269996), powerIntervalFromScaled (347226358361682311/250000000000000000:ℚ) (16136896664738,16148004395313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (345684270181/205579776000:ℚ) (31047334484250,31209104888487), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31338475387204,31503111535863)⟩,⟨powerIntervalFromScaled (1101002167869628271/1000000000000000000:ℚ) (11504547250476,11506866149158), powerIntervalFromScaled (46572642627422771/40000000000000000:ℚ) (12480737420495,12484715144826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (901155210931628271/1000000000000000000:ℚ) (8591430261050,8593303400813), powerIntervalFromScaled (38389126052242771/40000000000000000:ℚ) (9418014407215,9418825320312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1336096123647128271/1000000000000000000:ℚ) (15250983204908,15260242022004), powerIntervalFromScaled (56118069931394771/40000000000000000:ℚ) (16375159383552,16386776496004)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31338475387204,31503111535863), powerIntervalFromScaled (348650697551/205579776000:ℚ) (31631087740572,31798616742041)⟩,⟨powerIntervalFromScaled (22265542868272743/20000000000000000:ℚ) (11691852694007,11694480926780), powerIntervalFromScaled (588572270351620263/500000000000000000:ℚ) (12681544907847,12685877795195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116)⟩,⟨powerIntervalFromScaled (18213140146192743/20000000000000000:ℚ) (8723891630468,8725601948268), powerIntervalFromScaled (484864621655370263/500000000000000000:ℚ) (9561518400694,9562134032676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (26990837488974743/20000000000000000:ℚ) (15475054717095,15484774333478), powerIntervalFromScaled (708486847501670263/500000000000000000:ℚ) (16614097686474,16626230642387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (348650697551/205579776000:ℚ) (31631087740572,31798616742041), powerIntervalFromScaled (87533477809/51394944000:ℚ) (31925172673955,32095621721371)⟩,⟨powerIntervalFromScaled (1125525589640356541/1000000000000000000:ℚ) (11879695683218,11882638478652), powerIntervalFromScaled (297486880800555017/250000000000000000:ℚ) (12882952145506,12887645857795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (920113882279256541/1000000000000000000:ℚ) (8856357791770,8857902397033), powerIntervalFromScaled (244921513245955017/250000000000000000:ℚ) (9705063002481,9705480208264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1362961981678156541/1000000000000000000:ℚ) (15699717692649,15709904018382), powerIntervalFromScaled (357742774577630017/250000000000000000:ℚ) (16853697045502,16866352244796)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (31925172673955,32095621721371), powerIntervalFromScaled (117205708307/68526592000:ℚ) (32220731313018,32394127684023)⟩,⟨powerIntervalFromScaled (1137747348633222763/1000000000000000000:ℚ) (12068062099157,12071324630077), powerIntervalFromScaled (1202724842780053797/1000000000000000000:ℚ) (13084944642114,13090004783720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323)⟩,⟨powerIntervalFromScaled (929525660569022763/1000000000000000000:ℚ) (8988813815682,8990189879890), powerIntervalFromScaled (989598391310053797/1000000000000000000:ℚ) (9848632774338,9848848473839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1376356284378522763/1000000000000000000:ℚ) (15924958141549,15935617026892), powerIntervalFromScaled (1444943784599453797/1000000000000000000:ℚ) (17093943067128,17107126848137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (117205708307/68526592000:ℚ) (32220731313018,32394127684023), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32517764779523,32694135836020)⟩,⟨powerIntervalFromScaled (1149942263989898077/1000000000000000000:ℚ) (12256937976240,12260525359824), powerIntervalFromScaled (151934541333194447/125000000000000000:ℚ) (13287508057037,13292940174863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (938892168492898077/1000000000000000000:ℚ) (9121244945655,9122449702109), powerIntervalFromScaled (124933258872606947/125000000000000000:ℚ) (9992212448001,9992223625919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1389724623130398077/1000000000000000000:ℚ) (16150762206891,16161899442402), powerIntervalFromScaled (182361447739819447/125000000000000000:ℚ) (17334821489439,17348540128992)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32517764779523,32694135836020), powerIntervalFromScaled (354583552291/205579776000:ℚ) (32816274191360,32995647379275)⟩,⟨powerIntervalFromScaled (1162110180796589053/1000000000000000000:ℚ) (12446309498512,12450226796378), powerIntervalFromScaled (614100909844958497/500000000000000000:ℚ) (13490628196742,13496437780291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018)⟩,⟨powerIntervalFromScaled (948213233924289053/1000000000000000000:ℚ) (9253636594063,9254667337640), powerIntervalFromScaled (504644453182108497/500000000000000000:ℚ) (10135590627098,10135786921517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1403066840025489053/1000000000000000000:ℚ) (16377116162023,16388737478656), powerIntervalFromScaled (736407159971058497/500000000000000000:ℚ) (17576318179314,17590577892815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (354583552291/205579776000:ℚ) (32816274191360,32995647379275), powerIntervalFromScaled (14836115249/8565824000:ℚ) (33116260662572,33298663511615)⟩,⟨powerIntervalFromScaled (117425094560182663/100000000000000000:ℚ) (12636162996024,12640415214330), powerIntervalFromScaled (62045057212910433/50000000000000000:ℚ) (13694291011306,13700483492761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (95748868626872663/100000000000000000:ℚ) (9385974338534,9386828425446), powerIntervalFromScaled (50953335673800433/50000000000000000:ℚ) (10278934602531,10279341255704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (141638277864062663/100000000000000000:ℚ) (16604006407769,16616117476979), powerIntervalFromScaled (74335591497105433/50000000000000000:ℚ) (17818419129726,17833226071235)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (33116260662572,33298663511615), powerIntervalFromScaled (357549979661/205579776000:ℚ) (33417725303391,33603185426818)⟩,⟨powerIntervalFromScaled (296591101597749851/250000000000000000:ℚ) (12826484941357,12831077030902), powerIntervalFromScaled (626787070161598209/500000000000000000:ℚ) (13898482591082,13905063345391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116)⟩,⟨powerIntervalFromScaled (241679589109549851/250000000000000000:ℚ) (9518243918434,9518918765975), powerIntervalFromScaled (514399654976498209/500000000000000000:ℚ) (10422240836546,10422860670802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (357418071002949851/250000000000000000:ℚ) (16831419469742,16844025903591), powerIntervalFromScaled (750291972380548209/500000000000000000:ℚ) (18061110457135,18076470719456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (357549979661/205579776000:ℚ) (33417725303391,33603185426818), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33720669220260,33909214314639)⟩,⟨powerIntervalFromScaled (599225206281106227/500000000000000000:ℚ) (13017261946295,13022198802614), powerIntervalFromScaled (158277580669729003/125000000000000000:ℚ) (14103189163468,14110163508422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (487951038413006227/500000000000000000:ℚ) (9650431231488,9650924317788), powerIntervalFromScaled (129810814378066503/125000000000000000:ℚ) (10565494769385,10566330543197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (721467601304656227/500000000000000000:ℚ) (17059341995762,17072449347020), powerIntervalFromScaled (189303812348166503/125000000000000000:ℚ) (18304378398973,18320298013739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33720669220260,33909214314639), powerIntervalFromScaled (120172135677/68526592000:ℚ) (34025093515867,34216751360843)⟩,⟨powerIntervalFromScaled (1210508814901986627/1000000000000000000:ℚ) (13208480758601,13213767222075), powerIntervalFromScaled (1278840498330248127/1000000000000000000:ℚ) (14308397089816,14315770286139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414)⟩,⟨powerIntervalFromScaled (985039681282386627/1000000000000000000:ℚ) (9782522330541,9782831194313), powerIntervalFromScaled (1048128149487348127/1000000000000000000:ℚ) (10708681994091,10709736402312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1456171382313986627/1000000000000000000:ℚ) (17287760753357,17301374515617), powerIntervalFromScaled (1528251327918648127/1000000000000000000:ℚ) (18548209311212,18564694248974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (34025093515867,34216751360843), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34330999289171,34525797747233)⟩,⟨powerIntervalFromScaled (305634866390454879/250000000000000000:ℚ) (13400128258933,13405769114888), powerIntervalFromScaled (1291433539677463867/1000000000000000000:ℚ) (14514092862430,14521870113865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (248532751272504879/250000000000000000:ℚ) (9914503420426,9914625660708), powerIntervalFromScaled (1057724035678263867/1000000000000000000:ℚ) (10851788253477,10853063927582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (367345168098279879/250000000000000000:ℚ) (17516662627352,17530788235135), powerIntervalFromScaled (1542046269556163867/1000000000000000000:ℚ) (18792589665993,18809645836311)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34330999289171,34525797747233), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34638387635427,34836354651682)⟩,⟨powerIntervalFromScaled (1234542218035863511/1000000000000000000:ℚ) (13592191457868,13598191436689), powerIntervalFromScaled (1303999611281971391/1000000000000000000:ℚ) (14720263101709,14728449555110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1482562923477663511/1000000000000000000:ℚ) (17746034617536,17760677446400), powerIntervalFromScaled (1555815162560671391/1000000000000000000:ℚ) (19037506049378,19055139300914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34638387635427,34836354651682), powerIntervalFromScaled (60827674681/34263296000:ℚ) (34947259646219,35148423248158)⟩,⟨powerIntervalFromScaled (623258463568800849/500000000000000000:ℚ) (13784657493024,13791021270256), powerIntervalFromScaled (1316538556446269141/1000000000000000000:ℚ) (14926894553353,14935495298776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (747858993769600849/500000000000000000:ℚ) (17975863836394,17991029203052), powerIntervalFromScaled (1569557847237369141/1000000000000000000:ℚ) (19282945159130,19301161279740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (34947259646219,35148423248158), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35257616409483,35462004706755)⟩,⟨powerIntervalFromScaled (251692689795757951/200000000000000000:ℚ) (13977513626304,13984245822770), powerIntervalFromScaled (1329050219870588829/1000000000000000000:ℚ) (15133974085705,15142994156503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (301769143573677951/200000000000000000:ℚ) (18206137506939,18221830669368), powerIntervalFromScaled (1583274165310488829/1000000000000000000:ℚ) (19528893802592,19547698519423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35257616409483,35462004706755), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (635190820474037231/500000000000000000:ℚ) (14170747241232,14177852423139), powerIntervalFromScaled (1341534447629707491/1000000000000000000:ℚ) (15341488687169,15350933060089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (760972984526537231/500000000000000000:ℚ) (18436842960588,18453069118145), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (3518156803/12848736000:ℚ) (586173230965,593815368803)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (586173230965,593815368803), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1216048694956,1227804645080)⟩,⟨powerIntervalFromScaled (201297541987260057/500000000000000000:ℚ) (2652256185411,2657315435240), powerIntervalFromScaled (666200785713497333/1000000000000000000:ℚ) (5529553539244,5534259798235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871)⟩,⟨powerIntervalFromScaled (219594656497710057/500000000000000000:ℚ) (3011137270128,3016331385368), powerIntervalFromScaled (689749806482997333/1000000000000000000:ℚ) (5816971052450,5821498338643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1216048694956,1227804645080), powerIntervalFromScaled (22420179889/51394944000:ℚ) (1625488657937,1639029448178)⟩,⟨powerIntervalFromScaled (279508597356808537/500000000000000000:ℚ) (4281196395494,4286414765321), powerIntervalFromScaled (68622650775773311/100000000000000000:ℚ) (5773678237051,5778233810346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748)⟩,⟨powerIntervalFromScaled (301155264778308537/500000000000000000:ℚ) (4773321257105,4778392837652), powerIntervalFromScaled (72260881264323311/100000000000000000:ℚ) (6225582255965,6229820245047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (22420179889/51394944000:ℚ) (1625488657937,1639029448178), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (594467370641395661/1000000000000000000:ℚ) (4682923063498,4688027302889), powerIntervalFromScaled (718006257738702759/1000000000000000000:ℚ) (6167824450183,6172105727486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (761110097725502759/1000000000000000000:ℚ) (6715302729040,6719143475312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2362430221698,2378046619023)⟩,⟨powerIntervalFromScaled (80128937828224271/125000000000000000:ℚ) (5227474575106,5232345797336), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275)⟩,⟨powerIntervalFromScaled (86834195237574271/125000000000000000:ℚ) (5877642167152,5882129034197), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2362430221698,2378046619023), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2641545337744,2657651228129)⟩,⟨powerIntervalFromScaled (322865915391749461/500000000000000000:ℚ) (5283481298201,5288323785395), powerIntervalFromScaled (353487230112365701/500000000000000000:ℚ) (6030077098263,6034458467994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (351447863835349461/500000000000000000:ℚ) (5979396778829,5983813844005), powerIntervalFromScaled (380239332862665701/500000000000000000:ℚ) (6707177555077,6711025320920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2641545337744,2657651228129), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2937673963515,2954151756262)⟩,⟨powerIntervalFromScaled (129254198236687449/200000000000000000:ℚ) (5289917649522,5294756779697), powerIntervalFromScaled (44168683665261151/62500000000000000:ℚ) (6026649368595,6031033171893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (134369957321127449/200000000000000000:ℚ) (5598081801100,5602747293790), powerIntervalFromScaled (45786538801398651/62500000000000000:ℚ) (6351348761941,6355489841522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2937673963515,2954151756262), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3250973711558,3267696453104)⟩,⟨powerIntervalFromScaled (160666170658471751/250000000000000000:ℚ) (5246913436555,5251774782516), powerIntervalFromScaled (21946991224794279/31250000000000000:ℚ) (5972051959692,5976474146998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (176742817295471751/250000000000000000:ℚ) (6030037395389,6034418793323), powerIntervalFromScaled (23841576148938029/31250000000000000:ℚ) (6738743888385,6742564304185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (166918343717371751/250000000000000000:ℚ) (5547391992142,5552087756069), powerIntervalFromScaled (11372676446508077/15625000000000000:ℚ) (6291576375382,6295763962579)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3250973711558,3267696453104), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3581596255688,3598427914728)⟩,⟨powerIntervalFromScaled (126986203152238207/200000000000000000:ℚ) (5155064822916,5159971918162), powerIntervalFromScaled (693809572312457037/1000000000000000000:ℚ) (5866981667148,5871475701572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (140571163748218207/200000000000000000:ℚ) (5978901555016,5983318965958), powerIntervalFromScaled (758049423525857037/1000000000000000000:ℚ) (6675947286093,6679821901058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (131829543259778207/200000000000000000:ℚ) (5444366045279,5449121279886), powerIntervalFromScaled (718799908585257037/1000000000000000000:ℚ) (6177771950284,6182045827269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3581596255688,3598427914728), powerIntervalFromScaled (15788353/24185856:ℚ) (3929687809036,3946483541108)⟩,⟨powerIntervalFromScaled (623090735368633409/1000000000000000000:ℚ) (5015436868124,5020408997751), powerIntervalFromScaled (681240423237716351/1000000000000000000:ℚ) (5712585435597,5717180133008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (694663430028933409/1000000000000000000:ℚ) (5877517117863,5882004069144), powerIntervalFromScaled (749126190258716351/1000000000000000000:ℚ) (6561624808122,6565595912311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3929687809036,3946483541108), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4678837969116,4695093276535)⟩,⟨powerIntervalFromScaled (284428890092720491/500000000000000000:ℚ) (4391572728066,4396764926602), powerIntervalFromScaled (680561257434485881/1000000000000000000:ℚ) (5704279675163,5708879619447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (323905559284370491/500000000000000000:ℚ) (5308316840584,5313146312325), powerIntervalFromScaled (752124510811885881/1000000000000000000:ℚ) (6599969328338,6603908385454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4678837969116,4695093276535), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (329903101544312769/500000000000000000:ℚ) (5452301681258,5457052433884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (369407381038912769/500000000000000000:ℚ) (6430293224400,6434371643281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384), powerIntervalFromScaled (32078971637/25697472000:ℚ) (16218081500870,16254094445164)⟩,⟨powerIntervalFromScaled (14028318353238207/200000000000000000:ℚ) (207303499980,208460533301), powerIntervalFromScaled (443559482854485881/1000000000000000000:ℚ) (3054943512111,3060149725689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478), powerIntervalFromScaled (10202564383/8565824000:ℚ) (14640288332902,14665910555268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (284741093864885881/1000000000000000000:ℚ) (1600287171960,1604503349820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913)⟩,⟨powerIntervalFromScaled (21366858206618207/200000000000000000:ℚ) (382970312491,384768547429), powerIntervalFromScaled (505409401829385881/1000000000000000000:ℚ) (3695727008721,3701013166240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (32078971637/25697472000:ℚ) (16218081500870,16254094445164), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (30658039326886771/125000000000000000:ℚ) (1287212140638,1291006991149), powerIntervalFromScaled (5397533043268101/7812500000000000:ℚ) (5830931994740,5835450060234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/8565824000:ℚ) (14640288332902,14665910555268), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (10935624727286771/125000000000000000:ℚ) (286142270541,287606194805), powerIntervalFromScaled (8049221269251827/15625000000000000:ℚ) (3800085776746,3805369042405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (38336266665411771/125000000000000000:ℚ) (1783368120590,1787788557509), powerIntervalFromScaled (6110479221299351/7812500000000000:ℚ) (6987688186063,6991285553931)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21173963308937,21246953209569)⟩,⟨powerIntervalFromScaled (494859999266395661/1000000000000000000:ℚ) (3583741197395,3589025747635), powerIntervalFromScaled (749870444489302759/1000000000000000000:ℚ) (6571136270263,6575099454998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045)⟩,⟨powerIntervalFromScaled (320424067091595661/1000000000000000000:ℚ) (1901049985274,1905587258197), powerIntervalFromScaled (565578313736902759/1000000000000000000:ℚ) (4354690684958,4359892076643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21173963308937,21246953209569), powerIntervalFromScaled (7528801351/5139494400:ℚ) (22985600897666,23073523314962)⟩,⟨powerIntervalFromScaled (292468235212558537/500000000000000000:ℚ) (4573806935839,4578947255211), powerIntervalFromScaled (85980370874953311/100000000000000000:ℚ) (8022454383995,8024993014080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (201039381055108537/500000000000000000:ℚ) (2647295857915,2652352775314), powerIntervalFromScaled (66688956150893311/100000000000000000:ℚ) (5537894889985,5542596251695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (345866037217658537/500000000000000000:ℚ) (5841372990718,5845884128953), powerIntervalFromScaled (98503516498643311/100000000000000000:ℚ) (9782456904644,9782765860299)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (22985600897666,23073523314962), powerIntervalFromScaled (153358544579/102789888000:ℚ) (23921672274187,24017572598426)⟩,⟨powerIntervalFromScaled (720674911718759881/1000000000000000000:ℚ) (6201292968335,6205549255804), powerIntervalFromScaled (871195368652597333/1000000000000000000:ℚ) (8177972211262,8180334524244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684)⟩,⟨powerIntervalFromScaled (529335815614959881/1000000000000000000:ℚ) (3953689044649,3958960598806), powerIntervalFromScaled (673946848478397333/1000000000000000000:ℚ) (5623588811129,5628238821906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779)⟩,⟨powerIntervalFromScaled (844844399156059881/1000000000000000000:ℚ) (7819663650127,7822425683784), powerIntervalFromScaled (1005644775887897333/1000000000000000000:ℚ) (10082328848972,10082447722910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (23921672274187,24017572598426), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24878001258066,24982227147888)⟩,⟨powerIntervalFromScaled (766230768609674001/1000000000000000000:ℚ) (6781308883793,6785092084263), powerIntervalFromScaled (922229831352760869/1000000000000000000:ℚ) (8886082549165,8887589577485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (570629207382774001/1000000000000000000:ℚ) (4411535470793,4416722507741), powerIntervalFromScaled (720631674726060869/1000000000000000000:ℚ) (6200750264394,6205006959153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (899515130634074001/1000000000000000000:ℚ) (8568631028648,8570531899102), powerIntervalFromScaled (1066189663348460869/1000000000000000000:ℚ) (10978531956615,10980005868171)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24878001258066,24982227147888), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25854653524654,25967557483365)⟩,⟨powerIntervalFromScaled (202791083848704767/250000000000000000:ℚ) (7369120506943,7372351585685), powerIntervalFromScaled (243170673291305251/250000000000000000:ℚ) (9604027284484,9604584475085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572)⟩,⟨powerIntervalFromScaled (152821522514804767/250000000000000000:ℚ) (4877435534059,4882466458257), powerIntervalFromScaled (191679965396480251/250000000000000000:ℚ) (6787623974036,6791401620400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25854653524654,25967557483365), powerIntervalFromScaled (1189015421/755808000:ℚ) (26851693796415,26973633114085)⟩,⟨powerIntervalFromScaled (427730450473960057/500000000000000000:ℚ) (7963414525319,7966018963481), powerIntervalFromScaled (1022537378738142107/1000000000000000000:ℚ) (10329966549349,10330448789387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (325645982353410057/500000000000000000:ℚ) (5349974826437,5354782092609), powerIntervalFromScaled (812195051443242107/1000000000000000000:ℚ) (7382783410323,7386000834199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (503918565422310057/500000000000000000:ℚ) (10114361266522,10114526653850), powerIntervalFromScaled (1186400737730842107/1000000000000000000:ℚ) (12827057105406,12831650222868)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26851693796415,26973633114085), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27357879406901,27484471868267)⟩,⟨powerIntervalFromScaled (927473154981375209/1000000000000000000:ℚ) (8959875324472,8961288451298), powerIntervalFromScaled (1020172995988201391/1000000000000000000:ℚ) (10295192549693,10295623244093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288)⟩,⟨powerIntervalFromScaled (718999726323075209/1000000000000000000:ℚ) (6180277229938,6184549239527), powerIntervalFromScaled (807635429190301391/1000000000000000000:ℚ) (7322402570138,7325680064367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422)⟩,⟨powerIntervalFromScaled (1089828810556175209/1000000000000000000:ℚ) (11334878314921,11336920795782), powerIntervalFromScaled (1189197066903701391/1000000000000000000:ℚ) (12871119086915,12875791473935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27357879406901,27484471868267), powerIntervalFromScaled (32897722963/20557977600:ℚ) (27869185873079,28000522570298)⟩,⟨powerIntervalFromScaled (474862482957717077/500000000000000000:ℚ) (9275164936308,9276167125684), powerIntervalFromScaled (104403629985758169/100000000000000000:ℚ) (10647840435545,10648801604963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (369547088915117077/500000000000000000:ℚ) (6433840985709,6437916555841), powerIntervalFromScaled (82929986689948169/100000000000000000:ℚ) (7610677807960,7613662174429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (558589614315467077/500000000000000000:ℚ) (11751593426073,11754321232823), powerIntervalFromScaled (121829533111008169/100000000000000000:ℚ) (13332420693881,13337935891716)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (27869185873079,28000522570298), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28385621030448,28521793638462)⟩,⟨powerIntervalFromScaled (242952856573951909/250000000000000000:ℚ) (9591481010247,9592055477632), powerIntervalFromScaled (1067739644701135531/1000000000000000000:ℚ) (11001787523379,11003298038065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962)⟩,⟨powerIntervalFromScaled (189754975608076909/250000000000000000:ℚ) (6688418237239,6692282155827), powerIntervalFromScaled (850800744251135531/1000000000000000000:ℚ) (7900213109523,7902887298501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (286109271868976909/250000000000000000:ℚ) (12171559497604,12174999513319), powerIntervalFromScaled (1247308040505135531/1000000000000000000:ℚ) (13797402674028,13803790679418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28385621030448,28521793638462), powerIntervalFromScaled (83635566187/51394944000:ℚ) (28907192660348,29048293433565)⟩,⟨powerIntervalFromScaled (62108181283198183/62500000000000000:ℚ) (9908683307914,9908813831278), powerIntervalFromScaled (1091281243573690491/1000000000000000000:ℚ) (11356888989395,11358967123828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (48673455525341933/62500000000000000:ℚ) (6943864340223,6947501909070), powerIntervalFromScaled (872136299233690491/1000000000000000000:ℚ) (8190859626751,8193207137293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (73225056016248183/62500000000000000:ℚ) (12594645523282,12598824147445), powerIntervalFromScaled (1276233562628490491/1000000000000000000:ℚ) (14265930318599,14273220624615)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (28907192660348,29048293433565), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29433908490783,29580030259804)⟩,⟨powerIntervalFromScaled (507740893103447933/500000000000000000:ℚ) (10226305831081,10226634914413), powerIntervalFromScaled (557329673014439859/500000000000000000:ℚ) (11713003230193,11715666665855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032)⟩,⟨powerIntervalFromScaled (399179378415697933/500000000000000000:ℚ) (7200038741217,7203435773448), powerIntervalFromScaled (446652402975839859/500000000000000000:ℚ) (8482472397779,8484477275341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (599334598045247933/500000000000000000:ℚ) (13020723562100,13025666711538), powerIntervalFromScaled (652535150113239859/500000000000000000:ℚ) (14737871886705,14746093483298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29433908490783,29580030259804), powerIntervalFromScaled (170053649933/102789888000:ℚ) (29965776197230,30117012365614)⟩,⟨powerIntervalFromScaled (25926562820688559/25000000000000000:ℚ) (10544398280188,10545202076807), powerIntervalFromScaled (284468059179753127/250000000000000000:ℚ) (12069991711929,12073257540225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (20444219008711059/25000000000000000:ℚ) (7456804740660,7459947557904), powerIntervalFromScaled (228576143308803127/250000000000000000:ℚ) (8774910133244,8776556967083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (30641013969483559/25000000000000000:ℚ) (13449668576091,13455401686046), powerIntervalFromScaled (333454172468928127/250000000000000000:ℚ) (15213098453712,15222279828385)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (29965776197230,30117012365614), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30502803403422,30659247944502)⟩,⟨powerIntervalFromScaled (1058471540627190071/1000000000000000000:ℚ) (10862960992043,10864254055894), powerIntervalFromScaled (580459117036517129/500000000000000000:ℚ) (12427718831493,12431603556802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (837003781970590071/1000000000000000000:ℚ) (7714029278334,7716904707703), powerIntervalFromScaled (467566971662917129/500000000000000000:ℚ) (9068035021976,9069308942355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1252513585673890071/1000000000000000000:ℚ) (13881358281306,13887906306605), powerIntervalFromScaled (681235600341567129/500000000000000000:ℚ) (15691483771595,15701652910193)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30502803403422,30659247944502), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30773254187378,30932338332001)⟩,⟨powerIntervalFromScaled (548013547960768967/500000000000000000:ℚ) (11428902525493,11431097738410), powerIntervalFromScaled (1156355008660462883/1000000000000000000:ℚ) (12356627265793,12360387802172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187)⟩,⟨powerIntervalFromScaled (436191035224018967/500000000000000000:ℚ) (8194226872630,8196570510771), powerIntervalFromScaled (929461097679062883/1000000000000000000:ℚ) (8987903089816,8989280322464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238)⟩,⟨powerIntervalFromScaled (647803321515668967/500000000000000000:ℚ) (14582459409119,14590371888210), powerIntervalFromScaled (1360740409184162883/1000000000000000000:ℚ) (15662456782036,15672565380622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30773254187378,30932338332001), powerIntervalFromScaled (43209041873/25697472000:ℚ) (31044997682114,31206745135854)⟩,⟨powerIntervalFromScaled (1106752437840093181/1000000000000000000:ℚ) (11592173297816,11594636368058), powerIntervalFromScaled (583799141741815059/500000000000000000:ℚ) (12532019142987,12536087128416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (882017563136693181/1000000000000000000:ℚ) (8326582502690,8328772365259), powerIntervalFromScaled (469796942536415059/500000000000000000:ℚ) (9131190871032,9132382650004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1309128343011193181/1000000000000000000:ℚ) (14804671214379,14813026402786), powerIntervalFromScaled (687417463747715059/500000000000000000:ℚ) (15899324195527,15909929067544)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (31044997682114,31206745135854), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31318034826381,31482469365159)⟩,⟨powerIntervalFromScaled (1117434200864118233/1000000000000000000:ℚ) (11755500359306,11758234693273), powerIntervalFromScaled (294699679469657311/250000000000000000:ℚ) (12707511218070,12711890367353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580)⟩,⟨powerIntervalFromScaled (891608670031218233/1000000000000000000:ℚ) (8458988789508,8461021798368), powerIntervalFromScaled (237420741930182311/250000000000000000:ℚ) (9274566634065,9275569617971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1322624891795918233/1000000000000000000:ℚ) (15027517282224,15036321269996), powerIntervalFromScaled (347226358361682311/250000000000000000:ℚ) (16136896664738,16148004395313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31318034826381,31482469365159), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31592366555838,31759512025729)⟩,⟨powerIntervalFromScaled (1128072202082728271/1000000000000000000:ℚ) (11918868388309,11921877323908), powerIntervalFromScaled (47598244586886771/40000000000000000:ℚ) (12883087633978,12887781590531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (901155210931628271/1000000000000000000:ℚ) (8591430261050,8593303400813), powerIntervalFromScaled (38389126052242771/40000000000000000:ℚ) (9418014407215,9418825320312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1336096123647128271/1000000000000000000:ℚ) (15250983204908,15260242022004), powerIntervalFromScaled (56118069931394771/40000000000000000:ℚ) (16375159383552,16386776496004)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31592366555838,31759512025729), powerIntervalFromScaled (139938444529/82231910400:ℚ) (31867993803076,32037874120115)⟩,⟨powerIntervalFromScaled (22773325205540743/20000000000000000:ℚ) (12082262221644,12085549028526), powerIntervalFromScaled (600535139255320263/500000000000000000:ℚ) (13058732690470,13063745026537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116)⟩,⟨powerIntervalFromScaled (18213140146192743/20000000000000000:ℚ) (8723891630468,8725601948268), powerIntervalFromScaled (484864621655370263/500000000000000000:ℚ) (9561518400694,9562134032676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (26990837488974743/20000000000000000:ℚ) (15475054717095,15484774333478), powerIntervalFromScaled (708486847501670263/500000000000000000:ℚ) (16614097686474,16626230642387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (31867993803076,32037874120115), powerIntervalFromScaled (175618685051/102789888000:ℚ) (32144917497635,32317556647633)⟩,⟨powerIntervalFromScaled (1149216195890756541/1000000000000000000:ℚ) (12245666851416,12249234731218), powerIntervalFromScaled (303035253957105017/250000000000000000:ℚ) (13234430841037,13239765057910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (920113882279256541/1000000000000000000:ℚ) (8856357791770,8857902397033), powerIntervalFromScaled (244921513245955017/250000000000000000:ℚ) (9705063002481,9705480208264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1362961981678156541/1000000000000000000:ℚ) (15699717692649,15709904018382), powerIntervalFromScaled (357742774577630017/250000000000000000:ℚ) (16853697045502,16866352244796)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (32144917497635,32317556647633), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32423138566028,32598560604383)⟩,⟨powerIntervalFromScaled (1159721831001222763/1000000000000000000:ℚ) (12409067421949,12412919508532), powerIntervalFromScaled (1223168134816053797/1000000000000000000:ℚ) (13410166689913,13415826218155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323)⟩,⟨powerIntervalFromScaled (929525660569022763/1000000000000000000:ℚ) (8988813815682,8990189879890), powerIntervalFromScaled (989598391310053797/1000000000000000000:ℚ) (9848632774338,9848848473839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1376356284378522763/1000000000000000000:ℚ) (15924958141549,15935617026892), powerIntervalFromScaled (1444943784599453797/1000000000000000000:ℚ) (17093943067128,17107126848137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32423138566028,32598560604383), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32702657931767,32880886983277)⟩,⟨powerIntervalFromScaled (1170182989290898077/1000000000000000000:ℚ) (12572449226821,12576588586517), powerIntervalFromScaled (154268930673906947/125000000000000000:ℚ) (13585924989223,13591913188894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (938892168492898077/1000000000000000000:ℚ) (9121244945655,9122449702109), powerIntervalFromScaled (124933258872606947/125000000000000000:ℚ) (9992212448001,9992223625919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1389724623130398077/1000000000000000000:ℚ) (16150762206891,16161899442402), powerIntervalFromScaled (182361447739819447/125000000000000000:ℚ) (17334821489439,17348540128992)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32702657931767,32880886983277), powerIntervalFromScaled (710822292881/411159552000:ℚ) (32983476515378,33164536774056)⟩,⟨powerIntervalFromScaled (1180599496020989053/1000000000000000000:ℚ) (12735797706028,12740227337886), powerIntervalFromScaled (622545379584008497/500000000000000000:ℚ) (13761690636189,13768010797076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018)⟩,⟨powerIntervalFromScaled (948213233924289053/1000000000000000000:ℚ) (9253636594063,9254667337640), powerIntervalFromScaled (504644453182108497/500000000000000000:ℚ) (10135590627098,10135786921517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1403066840025489053/1000000000000000000:ℚ) (16377116162023,16388737478656), powerIntervalFromScaled (736407159971058497/500000000000000000:ℚ) (17576318179314,17590577892815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (32983476515378,33164536774056), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33265595234427,33449510963317)⟩,⟨powerIntervalFromScaled (119097117800362663/100000000000000000:ℚ) (12899098443221,12903821279254), powerIntervalFromScaled (62799294471420433/50000000000000000:ℚ) (13937448670472,13944104012317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (95748868626872663/100000000000000000:ℚ) (9385974338534,9386828425446), powerIntervalFromScaled (50953335673800433/50000000000000000:ℚ) (10278934602531,10279341255704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (141638277864062663/100000000000000000:ℚ) (16604006407769,16616117476979), powerIntervalFromScaled (74335591497105433/50000000000000000:ℚ) (17818419129726,17833226071235)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33265595234427,33449510963317), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33549015003538,33735810534534)⟩,⟨powerIntervalFromScaled (300324465894124851/250000000000000000:ℚ) (13062337163062,13067356068500), powerIntervalFromScaled (633418325547398209/500000000000000000:ℚ) (14113184271591,14120177944326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116)⟩,⟨powerIntervalFromScaled (241679589109549851/250000000000000000:ℚ) (9518243918434,9518918765975), powerIntervalFromScaled (514399654976498209/500000000000000000:ℚ) (10422240836546,10422860670802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (357418071002949851/250000000000000000:ℚ) (16831419469742,16844025903591), powerIntervalFromScaled (750291972380548209/500000000000000000:ℚ) (18061110457135,18076470719456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33549015003538,33735810534534), powerIntervalFromScaled (359584922779/205579776000:ℚ) (33833736734416,34023436468078)⟩,⟨powerIntervalFromScaled (605789691288456227/500000000000000000:ℚ) (13225499728657,13230817502197), powerIntervalFromScaled (159705357587716503/125000000000000000:ℚ) (14288882756424,14296217840405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (487951038413006227/500000000000000000:ℚ) (9650431231488,9650924317788), powerIntervalFromScaled (129810814378066503/125000000000000000:ℚ) (10565494769385,10566330543197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (721467601304656227/500000000000000000:ℚ) (17059341995762,17072449347020), powerIntervalFromScaled (189303812348166503/125000000000000000:ℚ) (18304378398973,18320298013739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (33833736734416,34023436468078), powerIntervalFromScaled (721952363117/411159552000:ℚ) (34119761335867,34312389741242)⟩,⟨powerIntervalFromScaled (1221815566317586627/1000000000000000000:ℚ) (13388572139096,13394191513158), powerIntervalFromScaled (1288404336370148127/1000000000000000000:ℚ) (14464529576819,14472209083064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414)⟩,⟨powerIntervalFromScaled (985039681282386627/1000000000000000000:ℚ) (9782522330541,9782831194313), powerIntervalFromScaled (1048128149487348127/1000000000000000000:ℚ) (10708681994091,10709736402312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1456171382313986627/1000000000000000000:ℚ) (17287760753357,17301374515617), powerIntervalFromScaled (1528251327918648127/1000000000000000000:ℚ) (18548209311212,18564694248974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (34119761335867,34312389741242), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34407089713819,34602671328260)⟩,⟨powerIntervalFromScaled (308001561890454879/250000000000000000:ℚ) (13551540527051,13557464168036), powerIntervalFromScaled (1299120897780163867/1000000000000000000:ℚ) (14640110317243,14648137187673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (248532751272504879/250000000000000000:ℚ) (9914503420426,9914625660708), powerIntervalFromScaled (1057724035678263867/1000000000000000000:ℚ) (10851788253477,10853063927582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (367345168098279879/250000000000000000:ℚ) (17516662627352,17530788235135), powerIntervalFromScaled (1542046269556163867/1000000000000000000:ℚ) (18792589665993,18809645836311)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34407089713819,34602671328260), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34695722771340,34894282200331)⟩,⟨powerIntervalFromScaled (1242151260500663511/1000000000000000000:ℚ) (13714391156488,13720621665034), powerIntervalFromScaled (1309792366146871391/1000000000000000000:ℚ) (14815610692565,14823987800244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1482562923477663511/1000000000000000000:ℚ) (17746034617536,17760677446400), powerIntervalFromScaled (1555815162560671391/1000000000000000000:ℚ) (19037506049378,19055139300914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34695722771340,34894282200331), powerIntervalFromScaled (365149957897/205579776000:ℚ) (34985661408659,35187223325636)⟩,⟨powerIntervalFromScaled (626125220364450849/500000000000000000:ℚ) (13877110420422,13883650331664), powerIntervalFromScaled (1320418564194069141/1000000000000000000:ℚ) (14991016545854,14999746695234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (747858993769600849/500000000000000000:ℚ) (17975863836394,17991029203052), powerIntervalFromScaled (1569557847237369141/1000000000000000000:ℚ) (19282945159130,19301161279740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (34985661408659,35187223325636), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35276906523187,35481495669363)⟩,⟨powerIntervalFromScaled (252460725044557951/200000000000000000:ℚ) (14039684838762,14046536622595), powerIntervalFromScaled (1330999316131388829/1000000000000000000:ℚ) (15166313846300,15175399773467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (301769143573677951/200000000000000000:ℚ) (18206137506939,18221830669368), powerIntervalFromScaled (1583274165310488829/1000000000000000000:ℚ) (19528893802592,19547698519423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35276906523187,35481495669363), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (636155326159237231/500000000000000000:ℚ) (14202101056238,14209267117581), powerIntervalFromScaled (1341534447629707491/1000000000000000000:ℚ) (15341488687169,15350933060089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (760972984526537231/500000000000000000:ℚ) (18436842960588,18453069118145), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T9Pack4Fast.wy smallRowParametersB8T9Pack4Fast.wz smallRowParametersB8T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6301006273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3475614273129/8000000000000:ℚ)):ℝ)*|v|^p+(((5661/31250:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5320785273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5068833273129/8000000000000:ℚ)):ℝ)*|v|^p+(((101379/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
