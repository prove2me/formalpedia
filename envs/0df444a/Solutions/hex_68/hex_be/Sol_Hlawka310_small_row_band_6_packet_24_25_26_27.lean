-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_24_25_26_27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:35:24.394953+00:00
-- url     : https://prove2.me/submissions/d9c30282-adcf-49be-b32c-d34c22c28668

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

def smallRowParametersB6T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8665025273129/8000000000000:ℚ),(5323969273129/8000000000000:ℚ),(-348683/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195313779517235673/200000000000000000:ℚ) (9659078757606,9659567369815)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913), powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282)⟩,⟨powerIntervalFromScaled (865260930012988151/1000000000000000000:ℚ) (8091863095903,8094361962903), powerIntervalFromScaled (198691675807851719/200000000000000000:ℚ) (9904443595631,9904582280604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768)⟩,⟨powerIntervalFromScaled (813074746864388151/1000000000000000000:ℚ) (7387954462935,7391216844410), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881), powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113)⟩,⟨powerIntervalFromScaled (832096826729888151/1000000000000000000:ℚ) (7642181048043,7645178483086), powerIntervalFromScaled (196748299267751719/200000000000000000:ℚ) (9763041915657,9763383355723)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282), powerIntervalFromScaled (1515040877/8565824000:ℚ) (233029976967,237102012482)⟩,⟨powerIntervalFromScaled (968430502370582913/1000000000000000000:ℚ) (9541544337618,9542197370231), powerIntervalFromScaled (128429167473952113/125000000000000000:ℚ) (10403275145482,10403875845634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768), powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503)⟩,⟨powerIntervalFromScaled (902627539368482913/1000000000000000000:ℚ) (8608167322965,8610048963389), powerIntervalFromScaled (121978740123639613/125000000000000000:ℚ) (9648387698135,9648891352696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113), powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317)⟩,⟨powerIntervalFromScaled (922441663187082913/1000000000000000000:ℚ) (8886012587910,8887543223974), powerIntervalFromScaled (124335136955477113/125000000000000000:ℚ) (9922282296914,9922395193371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (233029976967,237102012482), powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485)⟩,⟨powerIntervalFromScaled (496313493574571109/500000000000000000:ℚ) (9892319890377,9892476075284), powerIntervalFromScaled (1048704396867530903/1000000000000000000:ℚ) (10719404052357,10720491679134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (457085288803021109/500000000000000000:ℚ) (8769691071675,8771370220703), powerIntervalFromScaled (983488795066230903/1000000000000000000:ℚ) (9759373157393,9759719818564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317), powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529)⟩,⟨powerIntervalFromScaled (466641355422371109/500000000000000000:ℚ) (9039209504662,9040541168083), powerIntervalFromScaled (1003162558900830903/1000000000000000000:ℚ) (10046233239699,10046300917158)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485), powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338)⟩,⟨powerIntervalFromScaled (203032798004968469/200000000000000000:ℚ) (10222291933990,10222620167609), powerIntervalFromScaled (1043005170948270461/1000000000000000000:ℚ) (10634410054562,10635365409586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829)⟩,⟨powerIntervalFromScaled (186159478415148469/200000000000000000:ℚ) (9004015819916,9005393529921), powerIntervalFromScaled (965103545643970461/1000000000000000000:ℚ) (9493627849489,9494347309555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756)⟩,⟨powerIntervalFromScaled (189794729236608469/200000000000000000:ℚ) (9262402866210,9263437894620), powerIntervalFromScaled (984110853407570461/1000000000000000000:ℚ) (9768405086734,9768738890721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338), powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723)⟩,⟨powerIntervalFromScaled (1015196762547063691/1000000000000000000:ℚ) (10222774020192,10223102973392), powerIntervalFromScaled (13031753527076213/12500000000000000:ℚ) (10627486471166,10628431095036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (925220890047263691/1000000000000000000:ℚ) (8925207343960,8926687437310), powerIntervalFromScaled (11983765838546213/12500000000000000:ℚ) (9401634171794,9402480175553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128)⟩,⟨powerIntervalFromScaled (942060028406563691/1000000000000000000:ℚ) (9163848872413,9165015861011), powerIntervalFromScaled (12209884995076213/12500000000000000:ℚ) (9662289831113,9662773921966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611)⟩,⟨powerIntervalFromScaled (198757014917366097/200000000000000000:ℚ) (9909208893024,9909340693621), powerIntervalFromScaled (261498686908427149/250000000000000000:ℚ) (10678967753062,10679992327511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (178710164894906097/200000000000000000:ℚ) (8481824607380,8483861562258), powerIntervalFromScaled (239128327460777149/250000000000000000:ℚ) (9370260697065,9371149558090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148)⟩,⟨powerIntervalFromScaled (181296427666626097/200000000000000000:ℚ) (8661999683379,8663814324214), powerIntervalFromScaled (243320832321602149/250000000000000000:ℚ) (9611573892738,9612129212332)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611), powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500)⟩,⟨powerIntervalFromScaled (923353483287027943/1000000000000000000:ℚ) (8898865746067,8900379835323), powerIntervalFromScaled (512598335032312769/500000000000000000:ℚ) (10370207761689,10370758333350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (469135025550112769/500000000000000000:ℚ) (9109964310346,9111202796733)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330)⟩,⟨powerIntervalFromScaled (818335621467/1000000000000:ℚ) (7457992546327,7461183190057), powerIntervalFromScaled (950080410930772057/1000000000000000000:ℚ) (9278210809550,9279224529152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205)⟩,⟨powerIntervalFromScaled (1382900593159/2000000000000:ℚ) (5828760755611,5833350808528), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4546292331046,4562837200992)⟩,⟨powerIntervalFromScaled (209814462469/312500000000:ℚ) (5583236786040,5587984183356), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783)⟩,⟨powerIntervalFromScaled (170615508274772851/250000000000000000:ℚ) (5718247967860,5722910747284), powerIntervalFromScaled (175294264277631531/200000000000000000:ℚ) (8245697361344,8248017208595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (137945444696522851/250000000000000000:ℚ) (4190011398062,4195330080332), powerIntervalFromScaled (149916479754111531/200000000000000000:ℚ) (6559419241964,6563454192661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4546292331046,4562837200992), powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671)⟩,⟨powerIntervalFromScaled (126072280627572851/250000000000000000:ℚ) (3673087443127,3678456220305), powerIntervalFromScaled (145904134507351531/200000000000000000:ℚ) (6304186984049,6308430039902)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400)⟩,⟨powerIntervalFromScaled (546024194095769097/1000000000000000000:ℚ) (4126204257967,4131534402669), powerIntervalFromScaled (807291238416717087/1000000000000000000:ℚ) (7311200316233,7314540203278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754)⟩,⟨powerIntervalFromScaled (418419403060369097/1000000000000000000:ℚ) (2795323660453,2800524525365), powerIntervalFromScaled (676400998594517087/1000000000000000000:ℚ) (5644105096656,5648814927143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8468954580548,8475442567182)⟩,⟨powerIntervalFromScaled (335828348717569097/1000000000000000000:ℚ) (2026409627546,2031132496052), powerIntervalFromScaled (628796853496717087/1000000000000000000:ℚ) (5072570818973,5077594221712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589)⟩,⟨powerIntervalFromScaled (82507017380708281/200000000000000000:ℚ) (2738000526070,2743177625566), powerIntervalFromScaled (743997013348611849/1000000000000000000:ℚ) (6488038386768,6492133020621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (59035324717648281/200000000000000000:ℚ) (1677836102914,1682209569852), powerIntervalFromScaled (616012813202011849/1000000000000000000:ℚ) (4922407807270,4927498432991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8468954580548,8475442567182), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (33835833679248281/200000000000000000:ℚ) (743190370255,746012960268), powerIntervalFromScaled (533122247504011849/1000000000000000000:ℚ) (3984352326943,3989702766412)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065)⟩,⟨powerIntervalFromScaled (56684417534904327/200000000000000000:ℚ) (1580996005513,1585254478857), powerIntervalFromScaled (68754316229745791/100000000000000000:ℚ) (5780639392794,5785261492309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (36642567480624327/200000000000000000:ℚ) (835087110782,838116212981), powerIntervalFromScaled (56969438278275791/100000000000000000:ℚ) (4390492145884,4395765692304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13706400097464,13726420832774)⟩,⟨powerIntervalFromScaled (1126533500724327/200000000000000000:ℚ) (5121274538,5178176409), powerIntervalFromScaled (44399204521885791/100000000000000000:ℚ) (3048758063063,3054043905868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251)⟩,⟨powerIntervalFromScaled (3186649518840861/20000000000000000:ℚ) (680770522347,683443475841), powerIntervalFromScaled (127816879324967779/200000000000000000:ℚ) (5194441613177,5199405685592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (1690128992438861/20000000000000000:ℚ) (269202819515,270625709544), powerIntervalFromScaled (107879799413487779/200000000000000000:ℚ) (4053166609214,4058508107200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13706400097464,13726420832774), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72567986387787779/200000000000000000:ℚ) (2269234952166,2274148387381)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102)⟩,⟨powerIntervalFromScaled (8368148000420489/200000000000000000:ℚ) (96261120147,96915153357), powerIntervalFromScaled (59980930102776589/100000000000000000:ℚ) (4734144692202,4739310136857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (70825867560489/200000000000000000:ℚ) (89444095,90973299), powerIntervalFromScaled (52544648656756589/100000000000000000:ℚ) (3900708846254,3906067817576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61062610829799511/200000000000000000:ℚ) (1762794006170,1767261617926)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231)⟩,⟨powerIntervalFromScaled (5559170782416413/50000000000000000:ℚ) (402153515122,404042559902), powerIntervalFromScaled (211411916658157473/500000000000000000:ℚ) (2838475400367,2843693022032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (4470524720556413/50000000000000000:ℚ) (292361517680,293871445200), powerIntervalFromScaled (190815220599457473/500000000000000000:ℚ) (2443201112615,2448227486661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22171603404598,22253484018462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12682457788738587/50000000000000000:ℚ) (1344050419086,1347989814557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (200089820800362769/500000000000000000:ℚ) (2618869049239,2623991114214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (189284777590712769/500000000000000000:ℚ) (2414586460574,2419595535702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22171603404598,22253484018462), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (78660003658122973/250000000000000000:ℚ) (1842130586559,1846680708843)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (14434665577392221/200000000000000000:ℚ) (213721119144,214923081414), powerIntervalFromScaled (115370251822795673/200000000000000000:ℚ) (4471417833586,4476669344058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (55874455493052221/200000000000000000:ℚ) (1548056087955,1552273498176), powerIntervalFromScaled (151752010371015673/200000000000000000:ℚ) (6677244237333,6681178201556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (29767095842352221/200000000000000000:ℚ) (616169512866,618678768108), powerIntervalFromScaled (133164347554595673/200000000000000000:ℚ) (5515428415627,5520216523733)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692)⟩,⟨powerIntervalFromScaled (383723184471988151/1000000000000000000:ℚ) (2462826393751,2467864349147), powerIntervalFromScaled (61509518446071823/125000000000000000:ℚ) (3543681501758,3549046759584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876)⟩,⟨powerIntervalFromScaled (594759445153588151/1000000000000000000:ℚ) (4675948823382,4681135207559), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446)⟩,⟨powerIntervalFromScaled (454655515496588151/1000000000000000000:ℚ) (3156473322669,3161785819547), powerIntervalFromScaled (71097082097234323/125000000000000000:ℚ) (4380148929428,4385425136386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338)⟩,⟨powerIntervalFromScaled (403021977906209201/1000000000000000000:ℚ) (2646126179724,2651261521399), powerIntervalFromScaled (100687601666091719/200000000000000000:ℚ) (3664021707115,3669390457088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (616911120156509201/1000000000000000000:ℚ) (4932912720661,4937998858580), powerIntervalFromScaled (142901383046871719/200000000000000000:ℚ) (6115286713324,6119674125972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550)⟩,⟨powerIntervalFromScaled (467148764285009201/1000000000000000000:ℚ) (3284166799650,3289503961652), powerIntervalFromScaled (114887985603131719/200000000000000000:ℚ) (4444099712021,4449358901870)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503)⟩,⟨powerIntervalFromScaled (433856831468482913/1000000000000000000:ℚ) (2947482760455,2952738481848), powerIntervalFromScaled (482541408774979593/1000000000000000000:ℚ) (3443680273913,3449038103626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904)⟩,⟨powerIntervalFromScaled (648797679028382913/1000000000000000000:ℚ) (5310346340321,5315250118409), powerIntervalFromScaled (696569206735379593/1000000000000000000:ℚ) (5891997387346,5896544448016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640)⟩,⟨powerIntervalFromScaled (494173245154782913/1000000000000000000:ℚ) (3565797280641,3571163621354), powerIntervalFromScaled (546760546869679593/1000000000000000000:ℚ) (4134347430089,4139676191563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827)⟩,⟨powerIntervalFromScaled (216926742298190517/500000000000000000:ℚ) (2947449496300,2952705206974), powerIntervalFromScaled (60067842285377113/125000000000000000:ℚ) (3422833163751,3428188915476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (324796693160840517/500000000000000000:ℚ) (5319877011355,5324775666360), powerIntervalFromScaled (86959266201277113/125000000000000000:ℚ) (5880924450210,5885479110695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640), powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539)⟩,⟨powerIntervalFromScaled (245042819812590517/500000000000000000:ℚ) (3522730129773,3528094176072), powerIntervalFromScaled (67619925982139613/125000000000000000:ℚ) (4070331742239,4075670743243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330)⟩,⟨powerIntervalFromScaled (215507572632321109/500000000000000000:ℚ) (2919282407266,2924528845062), powerIntervalFromScaled (47573690305856269/100000000000000000:ℚ) (3372870274259,3378220289900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113)⟩,⟨powerIntervalFromScaled (323649706243171109/500000000000000000:ℚ) (5292415375543,5297328724567), powerIntervalFromScaled (69171829646516269/100000000000000000:ℚ) (5832066141459,5836653971837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186)⟩,⟨powerIntervalFromScaled (241443796639521109/500000000000000000:ℚ) (3447295215619,3452653386904), powerIntervalFromScaled (53207474419916269/100000000000000000:ℚ) (3972904527313,3978256286939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (85075108819607291/200000000000000000:ℚ) (2863570913331,2868797839045), powerIntervalFromScaled (468163040789930903/1000000000000000000:ℚ) (3294603851314,3299942705295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (128389502468387291/200000000000000000:ℚ) (5228521855643,5233468586834), powerIntervalFromScaled (684738665483430903/1000000000000000000:ℚ) (5746176349022,5750821040838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (94522262666527291/200000000000000000:ℚ) (3340500749218,3345846473386), powerIntervalFromScaled (520144017521430903/1000000000000000000:ℚ) (3843256338553,3848619658301)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477)⟩,⟨powerIntervalFromScaled (83394308162188469/200000000000000000:ℚ) (2781184206540,2786379370134), powerIntervalFromScaled (457864282878270461/1000000000000000000:ℚ) (3189117013795,3194436521103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (126714525589308469/200000000000000000:ℚ) (5129032881495,5134029321301), powerIntervalFromScaled (674776253859170461/1000000000000000000:ℚ) (5624282174731,5629004345122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143)⟩,⟨powerIntervalFromScaled (91858434628868469/200000000000000000:ℚ) (3203677473274,3208999950048), powerIntervalFromScaled (505208724497370461/1000000000000000000:ℚ) (3682890649055,3688259418933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342)⟩,⟨powerIntervalFromScaled (405843795785163691/1000000000000000000:ℚ) (2673274725231,2678422883499), powerIntervalFromScaled (5561109030671213/12500000000000000:ℚ) (3057770041791,3063058324732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (622213556897663691/1000000000000000000:ℚ) (4995064212601,5000123133908), powerIntervalFromScaled (8273463775671213/12500000000000000:ℚ) (5467690342960,5472506384121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195)⟩,⟨powerIntervalFromScaled (442969381999863691/1000000000000000000:ℚ) (3038490153704,3043773168945), powerIntervalFromScaled (6091442035346213/12500000000000000:ℚ) (3493636716402,3498998778733)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7041832726811,7053222978674)⟩,⟨powerIntervalFromScaled (78407539496106097/200000000000000000:ℚ) (2541286778492,2546368773310), powerIntervalFromScaled (429290807238794781/1000000000000000000:ℚ) (2902212284212,2907452909659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4878298122583,4894461186184)⟩,⟨powerIntervalFromScaled (121582775345906097/200000000000000000:ℚ) (4828018608481,4833148083766), powerIntervalFromScaled (646093663208394781/1000000000000000000:ℚ) (5277999146106,5282920125822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195), powerIntervalFromScaled (713423611/856582400:ℚ) (6724422296364,6736730844923)⟩,⟨powerIntervalFromScaled (84737382171126097/200000000000000000:ℚ) (2846955752867,2852176554652), powerIntervalFromScaled (466516822212894781/1000000000000000000:ℚ) (3277669325592,3283005409847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7041832726811,7053222978674), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267)⟩,⟨powerIntervalFromScaled (18780234928949423/50000000000000000:ℚ) (2386971467156,2391963378562), powerIntervalFromScaled (102783364560377149/250000000000000000:ℚ) (2724401837449,2729573043510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4878298122583,4894461186184), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (29536163914034423/50000000000000000:ℚ) (4629599088754,4634801395345), powerIntervalFromScaled (156871729666077149/250000000000000000:ℚ) (5057118586901,5062149209477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6724422296364,6736730844923), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758)⟩,⟨powerIntervalFromScaled (20074741346494423/50000000000000000:ℚ) (2631470169430,2636598423482), powerIntervalFromScaled (110718625321552149/250000000000000000:ℚ) (3037538072779,3042820823275)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621)⟩,⟨powerIntervalFromScaled (329260928374927943/1000000000000000000:ℚ) (1968698358176,1973369868096), powerIntervalFromScaled (12324057716516481/31250000000000000:ℚ) (2563433658286,2568527439568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614)⟩,⟨powerIntervalFromScaled (542065438775627943/1000000000000000000:ℚ) (4082512411393,4087849576446), powerIntervalFromScaled (4765688689134589/7812500000000000:ℚ) (4852370909209,4857490616744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7713540211539,7722773823655)⟩,⟨powerIntervalFromScaled (342779359871527943/1000000000000000000:ℚ) (2088063367374,2092838453909), powerIntervalFromScaled (13135627598372731/31250000000000000:ℚ) (2814115508738,2819323789512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (282816993506567553/1000000000000000000:ℚ) (1576060420764,1580312805715), powerIntervalFromScaled (171385326733162769/500000000000000000:ℚ) (2087985778641,2092760801147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (278087031445012769/500000000000000000:ℚ) (4238895763230,4244204704166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7713540211539,7722773823655), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (282816993506567553/1000000000000000000:ℚ) (1576060420764,1580312805715), powerIntervalFromScaled (178167989423162769/500000000000000000:ℚ) (2209974700735,2214845291777)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236)⟩,⟨powerIntervalFromScaled (417128873941/2500000000000:ℚ) (728279273150,731066839383), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612)⟩,⟨powerIntervalFromScaled (915519012597/2500000000000:ℚ) (2300113593065,2305048454217), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913155418773,9913553889392)⟩,⟨powerIntervalFromScaled (85209131913/625000000000:ℚ) (541951983768,544260858151), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (12887654672497851/250000000000000000:ℚ) (130630883527,131459893000), powerIntervalFromScaled (44697828984471531/200000000000000000:ℚ) (1116827924855,1120403885307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (59206452787497851/250000000000000000:ℚ) (1215662010747,1219403625962), powerIntervalFromScaled (84725505990071531/200000000000000000:ℚ) (2846372036695,2851592620770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913155418773,9913553889392), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38566872752811531/200000000000000000:ℚ) (900018206063,903184201210)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175151996867417087/1000000000000000000:ℚ) (781887558588,784799023133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (125034662255069097/1000000000000000000:ℚ) (477517129882,479640021695), powerIntervalFromScaled (360427304375517087/1000000000000000000:ℚ) (2247194615219,2252092382620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147982978538930903/1000000000000000000:ℚ) (611013131851,613508907175)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702), powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (92923616997690799/1000000000000000000:ℚ) (309319080714,310891023523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975)⟩,⟨powerIntervalFromScaled (12806134378209201/1000000000000000000:ℚ) (17030316124,17189390439), powerIntervalFromScaled (32586153347011719/200000000000000000:ℚ) (703379525208,706107606389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85030646413811849/1000000000000000000:ℚ) (271649289544,273081507738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (10996457912515677/125000000000000000:ℚ) (285504277745,286988723493), powerIntervalFromScaled (239594875564111849/1000000000000000000:ℚ) (1236512757921,1240287788055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (42506416598388151/1000000000000000000:ℚ) (98509864844,99175836962), powerIntervalFromScaled (25816296860496823/125000000000000000:ℚ) (995054493980,998408630713)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47056320387752079/1000000000000000000:ℚ) (114311321061,115059153189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754)⟩,⟨powerIntervalFromScaled (21332770021124327/200000000000000000:ℚ) (378464583389,380276020515), powerIntervalFromScaled (189212300579552079/1000000000000000000:ℚ) (875394275764,878509190400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743)⟩,⟨powerIntervalFromScaled (103505777120447921/1000000000000000000:ℚ) (362184348354,363941199316), powerIntervalFromScaled (38649154698655673/200000000000000000:ℚ) (902828741736,906000504020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23700515811471437/500000000000000000:ℚ) (115538463302,116292512580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (3868072793408029/40000000000000000:ℚ) (327890221629,329528521582), powerIntervalFromScaled (91456990053221437/500000000000000000:ℚ) (833095020534,836119809016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413)⟩,⟨powerIntervalFromScaled (57566307636178563/500000000000000000:ℚ) (423221756778,425178103660), powerIntervalFromScaled (8345184214219971/40000000000000000:ℚ) (1009885655444,1013267922962)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7311502118580929/250000000000000000:ℚ) (57004908161,57436087844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13379177105432,13397221076415)⟩,⟨powerIntervalFromScaled (111528477679440817/1000000000000000000:ℚ) (403980748755,405875693366), powerIntervalFromScaled (39455460750380929/250000000000000000:ℚ) (671348743454,673998401776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998)⟩,⟨powerIntervalFromScaled (36391613359944071/250000000000000000:ℚ) (596471477579,598928893302), powerIntervalFromScaled (196519122978859183/1000000000000000000:ℚ) (925289039807,928506433914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7629138367554721/250000000000000000:ℚ) (60664069411,61117381312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13379177105432,13397221076415), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109)⟩,⟨powerIntervalFromScaled (2164388277699213/20000000000000000:ℚ) (386566523065,388404740564), powerIntervalFromScaled (38878302606804721/250000000000000000:ℚ) (657030416987,659644302486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332)⟩,⟨powerIntervalFromScaled (37637706847220279/250000000000000000:ℚ) (626586306750,629122601861), powerIntervalFromScaled (4050956984746787/20000000000000000:ℚ) (967109424650,970409675406)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16142700179150669/500000000000000000:ℚ) (65876612358,66360897087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243)⟩,⟨powerIntervalFromScaled (26333388691467211/250000000000000000:ℚ) (371579155304,373367633870), powerIntervalFromScaled (76814476862900669/500000000000000000:ℚ) (645416756061,648001291427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982)⟩,⟨powerIntervalFromScaled (77557029195749331/500000000000000000:ℚ) (654564765773,657172445335), powerIntervalFromScaled (52039209027007789/250000000000000000:ℚ) (1006539463460,1009915412107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871), powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3455505973965791/100000000000000000:ℚ) (72760666797,73284935809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (102873509837216853/1000000000000000000:ℚ) (358952254792,360698142937), powerIntervalFromScaled (15217145064795791/100000000000000000:ℚ) (636478484566,639040223282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982), powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864)⟩,⟨powerIntervalFromScaled (15925374832784209/100000000000000000:ℚ) (680278474678,682950216334), powerIntervalFromScaled (213343452663183147/1000000000000000000:ℚ) (1043440989188,1046885734891)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7465597309212331/200000000000000000:ℚ) (81459071602,82032505693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663)⟩,⟨powerIntervalFromScaled (2016836558016861/20000000000000000:ℚ) (348628799057,350339384311), powerIntervalFromScaled (30228604869632331/200000000000000000:ℚ) (630195351297,632740955476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450)⟩,⟨powerIntervalFromScaled (32593510790747669/200000000000000000:ℚ) (703611873564,706340515707), powerIntervalFromScaled (4362102579557139/20000000000000000:ℚ) (1077687074945,1081193959490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20303291299315223/500000000000000000:ℚ) (92135739752,92767669131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (49620499962670237/500000000000000000:ℚ) (340562076277,342244765235), powerIntervalFromScaled (75272972962815223/500000000000000000:ℚ) (626556584763,629092803083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962)⟩,⟨powerIntervalFromScaled (83126592176884777/500000000000000000:ℚ) (724461532049,727240059622), powerIntervalFromScaled (111219676622029763/500000000000000000:ℚ) (1109161490708,1112724081473)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44393198990214853/1000000000000000000:ℚ) (104972140587,105672008728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459)⟩,⟨powerIntervalFromScaled (49036730861476573/500000000000000000:ℚ) (334716561723,336378861397), powerIntervalFromScaled (150382436789214853/1000000000000000000:ℚ) (625561277055,628094922699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573)⟩,⟨powerIntervalFromScaled (169108398570185147/1000000000000000000:ℚ) (742735599437,745557127776), powerIntervalFromScaled (113171834544223427/500000000000000000:ℚ) (1137758256821,1141370328284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48690138308117887/1000000000000000000:ℚ) (120164119433,120941433899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (97341596441229073/1000000000000000000:ℚ) (331068700459,332718200771), powerIntervalFromScaled (150654670864517887/1000000000000000000:ℚ) (627218688937,629756617388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589)⟩,⟨powerIntervalFromScaled (171531003390882113/1000000000000000000:ℚ) (758353372652,761211129700), powerIntervalFromScaled (229815673073970927/1000000000000000000:ℚ) (1163381279683,1167036793668)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16214495201783,16250817296694)⟩,⟨powerIntervalFromScaled (2725127925162363/1000000000000000000:ℚ) (1770378030,1792823503), powerIntervalFromScaled (1337491417776653/25000000000000000:ℚ) (137919160267,138783433939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060)⟩,⟨powerIntervalFromScaled (97047736888562363/1000000000000000000:ℚ) (329607569827,331251926963), powerIntervalFromScaled (3784119416336653/25000000000000000:ℚ) (631548470304,634097556881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18553433245159,18606598699647)⟩,⟨powerIntervalFromScaled (4337971282098347/25000000000000000:ℚ) (771244964785,774132271948), powerIntervalFromScaled (232853012370137637/1000000000000000000:ℚ) (1185944058329,1189637143139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16214495201783,16250817296694), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608)⟩,⟨powerIntervalFromScaled (1785869863241837/250000000000000000:ℚ) (7250192238,7327032889), powerIntervalFromScaled (29411982936587539/500000000000000000:ℚ) (158454112183,159414798029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (24298541926341837/250000000000000000:ℚ) (330335398567,331982318841), powerIntervalFromScaled (76257419581437539/500000000000000000:ℚ) (638580792602,641147909569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18553433245159,18606598699647), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888)⟩,⟨powerIntervalFromScaled (87534919232212461/500000000000000000:ℚ) (781351061502,784261313357), powerIntervalFromScaled (58863345643758163/250000000000000000:ℚ) (1205369453060,1209094381641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16624543501201,16663710738547)⟩,⟨powerIntervalFromScaled (96644488659779/8000000000000000:ℚ) (15637397257,15785424984), powerIntervalFromScaled (64665234805436883/1000000000000000000:ℚ) (181993348540,183059770544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391)⟩,⟨powerIntervalFromScaled (782265019184579/8000000000000000:ℚ) (333267924829,334925148626), powerIntervalFromScaled (154106901710036883/1000000000000000000:ℚ) (648356392353,650948385455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19103329652110,19160661606144)⟩,⟨powerIntervalFromScaled (176181903082763117/1000000000000000000:ℚ) (788622755983,791549399018), powerIntervalFromScaled (1900916205417821/8000000000000000:ℚ) (1221589509342,1225340676584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16624543501201,16663710738547), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (17538700607678171/1000000000000000000:ℚ) (26979460107,27213201243), powerIntervalFromScaled (14205118313047779/200000000000000000:ℚ) (208767302546,209948584828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (98816810242578171/1000000000000000000:ℚ) (338434582298,340109867638), powerIntervalFromScaled (31228593523587779/200000000000000000:ℚ) (660926527570,663550191853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19103329652110,19160661606144), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (35370604705132221/200000000000000000:ℚ) (793021455808,795957966355), powerIntervalFromScaled (239334228146521829/1000000000000000000:ℚ) (1234545331793,1238317231055)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (43852274483/34263296000:ℚ) (17040096467271,17082195146218)⟩,⟨powerIntervalFromScaled (4704036478100489/200000000000000000:ℚ) (41445562614,41778469078), powerIntervalFromScaled (77907124865003023/1000000000000000000:ℚ) (239011315865,240316311494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390)⟩,⟨powerIntervalFromScaled (20059473614660489/200000000000000000:ℚ) (345878511682,347579616916), powerIntervalFromScaled (158625001807603023/1000000000000000000:ℚ) (676352851361,679014906144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19661860694309,19723500161528)⟩,⟨powerIntervalFromScaled (177081216817896977/1000000000000000000:ℚ) (794518857502,797458718994), powerIntervalFromScaled (48122063828099511/200000000000000000:ℚ) (1244187004357,1247974203301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (43852274483/34263296000:ℚ) (17040096467271,17082195146218), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585)⟩,⟨powerIntervalFromScaled (15013624527682049/500000000000000000:ℚ) (59246354431,59691130903), powerIntervalFromScaled (21327971395798693/250000000000000000:ℚ) (272964739753,274401960285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (51113455981182049/500000000000000000:ℚ) (355656402926,357391068138), powerIntervalFromScaled (40388733073948693/250000000000000000:ℚ) (694707209210,697414272117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19661860694309,19723500161528), powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337)⟩,⟨powerIntervalFromScaled (44216134280151307/250000000000000000:ℚ) (793096986466,796033666138), powerIntervalFromScaled (120720334409917951/500000000000000000:ℚ) (1250473553972,1254270669762)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012)⟩,⟨powerIntervalFromScaled (782369231128451/50000000000000000:ℚ) (22831537816,23034949714), powerIntervalFromScaled (122821494442698481/1000000000000000000:ℚ) (465202612205,467288561605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (3923084204433451/50000000000000000:ℚ) (241504398393,242819331651), powerIntervalFromScaled (194514257859198481/1000000000000000000:ℚ) (911511794615,914701293677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337), powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949)⟩,⟨powerIntervalFromScaled (146621468062701519/1000000000000000000:ℚ) (602806486831,605280676738), powerIntervalFromScaled (13536767208556549/50000000000000000:ℚ) (1478544117067,1482671487199)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18103127690517,18152937755156)⟩,⟨powerIntervalFromScaled (484813147670027/15625000000000000:ℚ) (62157350479,62619600213), powerIntervalFromScaled (70800858183603941/500000000000000000:ℚ) (572854966972,575248974030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (2629657103318179/31250000000000000:ℚ) (267538721074,268955247468), powerIntervalFromScaled (101983535349503941/500000000000000000:ℚ) (977039085990,980358617332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21096085420572,21169120249937)⟩,⟨powerIntervalFromScaled (71305058054246059/500000000000000000:ℚ) (578832977078,581243166977), powerIntervalFromScaled (8455944000850571/31250000000000000:ℚ) (1477384687578,1481510516028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18103127690517,18152937755156), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330)⟩,⟨powerIntervalFromScaled (24272404041986737/500000000000000000:ℚ) (119639767655,120414458148), powerIntervalFromScaled (16251424711616589/100000000000000000:ℚ) (700750478990,703472204999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (45831755701486737/500000000000000000:ℚ) (303201888514,304751621130), powerIntervalFromScaled (21524893901586589/100000000000000000:ℚ) (1057103272638,1060573002199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21096085420572,21169120249937), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983)⟩,⟨powerIntervalFromScaled (13678152588933411/100000000000000000:ℚ) (544552993717,546869130784), powerIntervalFromScaled (134315274340663263/500000000000000000:ℚ) (1461758040310,1465862960098)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933)⟩,⟨powerIntervalFromScaled (1163568283906413/50000000000000000:ℚ) (40805704920,41134405129), powerIntervalFromScaled (127419634250657473/500000000000000000:ℚ) (1353286220956,1357239131970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (2272729654686413/50000000000000000:ℚ) (108664078945,109383047901), powerIntervalFromScaled (148819550309907473/500000000000000000:ℚ) (1698352906878,1702749672674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767)⟩,⟨powerIntervalFromScaled (29928163291392527/500000000000000000:ℚ) (162538897874,163518279699), powerIntervalFromScaled (16299320945263587/50000000000000000:ℚ) (1940121410839,1944766579767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (156466037863062769/500000000000000000:ℚ) (1827520070977,1832055379462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (167472943385112769/500000000000000000:ℚ) (2018624336864,2023340418576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (16757000823687231/500000000000000000:ℚ) (69576195702,70082093065), powerIntervalFromScaled (78660003658122973/250000000000000000:ℚ) (1842130586559,1846680708843)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T24Pack4Fast.wy smallRowParametersB6T24Pack4Fast.wz smallRowParametersB6T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T25Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9265627273129/8000000000000:ℚ),(5805275273129/8000000000000:ℚ),(-495307/1000000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211)⟩,⟨powerIntervalFromScaled (871306050287231/500000000000000000:ℚ) (920404723,932963503), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211), powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988)⟩,⟨powerIntervalFromScaled (859060256742388151/1000000000000000000:ℚ) (8007169289010,8009764902543), powerIntervalFromScaled (1073801773185330903/1000000000000000000:ℚ) (11096214969869,11097900774953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (753268041949588151/1000000000000000000:ℚ) (6606656667202,6610651498499), powerIntervalFromScaled (1049100922792830903/1000000000000000000:ℚ) (10725325481005,10726422359817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913), powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485)⟩,⟨powerIntervalFromScaled (831724451492688151/1000000000000000000:ℚ) (7637178254442,7640181023432), powerIntervalFromScaled (1072002061665930903/1000000000000000000:ℚ) (11069057746064,11070699806089)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988), powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392)⟩,⟨powerIntervalFromScaled (204247256743888469/200000000000000000:ℚ) (10311738131775,10312200444171), powerIntervalFromScaled (274830607753427149/250000000000000000:ℚ) (11483565285488,11485885508209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (173484184697048469/200000000000000000:ℚ) (8121432187248,8123896972399), powerIntervalFromScaled (248601353078977149/250000000000000000:ℚ) (9918259355724,9918378072027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611)⟩,⟨powerIntervalFromScaled (193531034719508469/200000000000000000:ℚ) (9530370845137,9531039399151), powerIntervalFromScaled (268076759405052149/250000000000000000:ℚ) (11073658284102,11075307747858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1010887192263227943/1000000000000000000:ℚ) (10159441509374,10159676215160), powerIntervalFromScaled (539192401125162769/500000000000000000:ℚ) (11165466510879,11167264306386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611), powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500)⟩,⟨powerIntervalFromScaled (923353483287027943/1000000000000000000:ℚ) (8898865746067,8900379835323), powerIntervalFromScaled (512598335032312769/500000000000000000:ℚ) (10370207761689,10370758333350)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753)⟩,⟨powerIntervalFromScaled (9476954824247/10000000000000:ℚ) (9244157445279,9245217019322), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205)⟩,⟨powerIntervalFromScaled (1382900593159/2000000000000:ℚ) (5828760755611,5833350808528), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330)⟩,⟨powerIntervalFromScaled (818335621467/1000000000000:ℚ) (7457992546327,7461183190057), powerIntervalFromScaled (950080410930772057/1000000000000000000:ℚ) (9278210809550,9279224529152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782)⟩,⟨powerIntervalFromScaled (215422741499797851/250000000000000000:ℚ) (8043067197617,8045621963166), powerIntervalFromScaled (201115742248031531/200000000000000000:ℚ) (10081600109999,10081719768583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (137945444696522851/250000000000000000:ℚ) (4190011398062,4195330080332), powerIntervalFromScaled (149916479754111531/200000000000000000:ℚ) (6559419241964,6563454192661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783)⟩,⟨powerIntervalFromScaled (170615508274772851/250000000000000000:ℚ) (5718247967860,5722910747284), powerIntervalFromScaled (175294264277631531/200000000000000000:ℚ) (8245697361344,8248017208595)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196)⟩,⟨powerIntervalFromScaled (783324977016169097/1000000000000000000:ℚ) (6995858825617,6999504685036), powerIntervalFromScaled (986510186140317087/1000000000000000000:ℚ) (9803266771868,9803550835389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754)⟩,⟨powerIntervalFromScaled (418419403060369097/1000000000000000000:ℚ) (2795323660453,2800524525365), powerIntervalFromScaled (676400998594517087/1000000000000000000:ℚ) (5644105096656,5648814927143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400)⟩,⟨powerIntervalFromScaled (546024194095769097/1000000000000000000:ℚ) (4126204257967,4131534402669), powerIntervalFromScaled (807291238416717087/1000000000000000000:ℚ) (7311200316233,7314540203278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653)⟩,⟨powerIntervalFromScaled (143251787259428281/200000000000000000:ℚ) (6137236452957,6141607523376), powerIntervalFromScaled (981663299886311849/1000000000000000000:ℚ) (9732883287372,9733267587310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (59035324717648281/200000000000000000:ℚ) (1677836102914,1682209569852), powerIntervalFromScaled (616012813202011849/1000000000000000000:ℚ) (4922407807270,4927498432991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589)⟩,⟨powerIntervalFromScaled (82507017380708281/200000000000000000:ℚ) (2738000526070,2743177625566), powerIntervalFromScaled (743997013348611849/1000000000000000000:ℚ) (6488038386768,6492133020621)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010)⟩,⟨powerIntervalFromScaled (150132028536004327/200000000000000000:ℚ) (6573221158593,6577244438229), powerIntervalFromScaled (454494191633221437/500000000000000000:ℚ) (8697058195322,8698828940243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487)⟩,⟨powerIntervalFromScaled (60142783806464327/200000000000000000:ℚ) (1724082100066,1728507572982), powerIntervalFromScaled (243264659955821437/500000000000000000:ℚ) (3485395619984,3490757056236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9675781148123,9677250869035)⟩,⟨powerIntervalFromScaled (82109932775504327/200000000000000000:ℚ) (2718744152468,2723912877444), powerIntervalFromScaled (302189049713171437/500000000000000000:ℚ) (4786992587804,4792138113304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677)⟩,⟨powerIntervalFromScaled (735490760153240817/1000000000000000000:ℚ) (6379805168480,6383988111381), powerIntervalFromScaled (91002012263595791/100000000000000000:ℚ) (8711503657656,8713256255837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (256188671943040817/1000000000000000000:ℚ) (1363782369061,1367750528269), powerIntervalFromScaled (45909270925695791/100000000000000000:ℚ) (3201642242371,3206964309892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9675781148123,9677250869035), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065)⟩,⟨powerIntervalFromScaled (356397922214440817/1000000000000000000:ℚ) (2210536748532,2215407756720), powerIntervalFromScaled (56870455089925791/100000000000000000:ℚ) (4379336588429,4384613002835)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191)⟩,⟨powerIntervalFromScaled (14484264092960861/20000000000000000:ℚ) (6237201727652,6241496930179), powerIntervalFromScaled (915031732655617887/1000000000000000000:ℚ) (8781779404646,8783443224072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580)⟩,⟨powerIntervalFromScaled (4304441544182861/20000000000000000:ℚ) (1056910283705,1060379662158), powerIntervalFromScaled (435603333170617887/1000000000000000000:ℚ) (2964857223410,2970118468307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12294688273154,12306452528019)⟩,⟨powerIntervalFromScaled (6074430369304861/20000000000000000:ℚ) (1749366942518,1753820080580), powerIntervalFromScaled (535288732728017887/1000000000000000000:ℚ) (4008062135013,4013409687899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517)⟩,⟨powerIntervalFromScaled (716953396642862363/1000000000000000000:ℚ) (6145943703277,6150308259176), powerIntervalFromScaled (184823126604607779/200000000000000000:ℚ) (8909613637172,8911113869124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (177946535949362363/1000000000000000000:ℚ) (800205185343,803157734416), powerIntervalFromScaled (83203591748767779/200000000000000000:ℚ) (2771884169365,2777075525850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12294688273154,12306452528019), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251)⟩,⟨powerIntervalFromScaled (252772562269462363/1000000000000000000:ℚ) (1337260479085,1341189879170), powerIntervalFromScaled (100802222873987779/200000000000000000:ℚ) (3670125429306,3675494201189)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500)⟩,⟨powerIntervalFromScaled (142748304252460489/200000000000000000:ℚ) (6105705488494,6110099998676), powerIntervalFromScaled (937355730673898481/1000000000000000000:ℚ) (9096979889541,9098235535262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (28896321952980489/200000000000000000:ℚ) (589979485120,592419608910), powerIntervalFromScaled (400435000137498481/1000000000000000000:ℚ) (2621314205635,2626437478461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15251118481838,15280948566923)⟩,⟨powerIntervalFromScaled (40728968064000489/200000000000000000:ℚ) (974781767713,978096928988), powerIntervalFromScaled (474797814597698481/1000000000000000000:ℚ) (3363134419827,3368483192556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917)⟩,⟨powerIntervalFromScaled (22321429967961929/31250000000000000:ℚ) (6112517784225,6116907250276), powerIntervalFromScaled (95491251983526589/100000000000000000:ℚ) (9347327741805,9348247833298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (3591757790374429/31250000000000000:ℚ) (422166160990,424119172955), powerIntervalFromScaled (38894471658486589/100000000000000000:ℚ) (2512008777232,2517074757791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15251118481838,15280948566923), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102)⟩,⟨powerIntervalFromScaled (1222053593408451/7812500000000000:ℚ) (662660472128,665288477600), powerIntervalFromScaled (44771516798406589/100000000000000000:ℚ) (3086232006326,3091527741923)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11905476504585,11915093696006)⟩,⟨powerIntervalFromScaled (39009493823541413/50000000000000000:ℚ) (6954934546665,6958618615693), powerIntervalFromScaled (181597415200008871/200000000000000000:ℚ) (8683046071543,8684834385445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021)⟩,⟨powerIntervalFromScaled (8285593238466413/50000000000000000:ℚ) (721013234088,723783572400), powerIntervalFromScaled (62472989784708871/200000000000000000:ℚ) (1822676749587,1827207109798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17694207442705,17741015723623)⟩,⟨powerIntervalFromScaled (9879883685456413/50000000000000000:ℚ) (932727745238,935960075725), powerIntervalFromScaled (70711668208188871/200000000000000000:ℚ) (2184818148093,2189669853721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11905476504585,11915093696006), powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111)⟩,⟨powerIntervalFromScaled (785851571226942821/1000000000000000000:ℚ) (7028895159233,7032509919224), powerIntervalFromScaled (459047094936307473/500000000000000000:ℚ) (8824810842641,8826419896069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (156190573277742821/1000000000000000000:ℚ) (661221345112,663845747984), powerIntervalFromScaled (153783634973507473/500000000000000000:ℚ) (1781867297955,1786355213339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17694207442705,17741015723623), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231)⟩,⟨powerIntervalFromScaled (177963494514942821/1000000000000000000:ℚ) (800316754423,803269551841), powerIntervalFromScaled (169610548030307473/500000000000000000:ℚ) (2056429397074,2061178027946)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13137369597787,13153976702011)⟩,⟨powerIntervalFromScaled (198152820642227027/250000000000000000:ℚ) (7117523084523,7121053298201), powerIntervalFromScaled (929310053709993769/1000000000000000000:ℚ) (8982974959879,8984380103604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36928438782702027/250000000000000000:ℚ) (609387575849,611879088446), powerIntervalFromScaled (303827823719193769/1000000000000000000:ℚ) (1750262778696,1754716887094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19431644969746,19491499874067)⟩,⟨powerIntervalFromScaled (39714741340827027/250000000000000000:ℚ) (677812779379,680478440563), powerIntervalFromScaled (325437910138493769/1000000000000000000:ℚ) (1935347469620,1939988178486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13137369597787,13153976702011), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (400239283175466191/500000000000000000:ℚ) (7221114012751,7224543369625), powerIntervalFromScaled (470821520110762769/500000000000000000:ℚ) (9157915359140,9159090243394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (150577932934812769/500000000000000000:ℚ) (1727790234380,1732219798199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19431644969746,19491499874067), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (156107751512812769/500000000000000000:ℚ) (1821401143495,1825930197334)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T25Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T25Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (138678355774655673/200000000000000000:ℚ) (5852719500891,5857293382203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167256431166395673/200000000000000000:ℚ) (7698481426003,7701418505712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (138678355774655673/200000000000000000:ℚ) (5852719500891,5857293382203)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198)⟩,⟨powerIntervalFromScaled (444246791121388151/1000000000000000000:ℚ) (3051317509132,3056604048893), powerIntervalFromScaled (124419645803431719/200000000000000000:ℚ) (4993709801160,4998769327640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (553688119057688151/1000000000000000000:ℚ) (4211206161486,4216520721756), powerIntervalFromScaled (150504269650231719/200000000000000000:ℚ) (6597077928409,6601080934955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338)⟩,⟨powerIntervalFromScaled (339798976807388151/1000000000000000000:ℚ) (2061556519425,2066309486081), powerIntervalFromScaled (109079543961571719/200000000000000000:ℚ) (4119280210495,4124611512911)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030)⟩,⟨powerIntervalFromScaled (530303720815782913/1000000000000000000:ℚ) (3953573356356,3958927235985), powerIntervalFromScaled (75985328176189613/125000000000000000:ℚ) (4827655510856,4832785130428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (626368455961382913/1000000000000000000:ℚ) (5043936808288,5048973535475), powerIntervalFromScaled (89666573868789613/125000000000000000:ℚ) (6150699748264,6155060738232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827)⟩,⟨powerIntervalFromScaled (410628554236082913/1000000000000000000:ℚ) (2719508479497,2724677540659), powerIntervalFromScaled (62913099123739613/125000000000000000:ℚ) (3662603391108,3667972133868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (611819262610330903/1000000000000000000:ℚ) (4873461795148,4878572899093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (311669404134121109/500000000000000000:ℚ) (5008285270234,5013338256060), powerIntervalFromScaled (707934305573430903/1000000000000000000:ℚ) (6033165704508,6037613237025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (491952912166830903/1000000000000000000:ℚ) (3542383228817,3547748416831)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782)⟩,⟨powerIntervalFromScaled (112234905016088469/200000000000000000:ℚ) (4294766829058,4300063630356), powerIntervalFromScaled (593928593052570461/1000000000000000000:ℚ) (4666395709383,4671585430336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (126714525589308469/200000000000000000:ℚ) (5129032881495,5134029321301), powerIntervalFromScaled (674776253859170461/1000000000000000000:ℚ) (5624282174731,5629004345122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477)⟩,⟨powerIntervalFromScaled (83394308162188469/200000000000000000:ℚ) (2781184206540,2786379370134), powerIntervalFromScaled (457864282878270461/1000000000000000000:ℚ) (3189117013795,3194436521103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787)⟩,⟨powerIntervalFromScaled (558675696640663691/1000000000000000000:ℚ) (4266818028481,4272121035815), powerIntervalFromScaled (7367439995069963/12500000000000000:ℚ) (4614379943327,4619587330913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (622213556897663691/1000000000000000000:ℚ) (4995064212601,5000123133908), powerIntervalFromScaled (8273463775671213/12500000000000000:ℚ) (5467690342960,5472506384121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342)⟩,⟨powerIntervalFromScaled (405843795785163691/1000000000000000000:ℚ) (2673274725231,2678422883499), powerIntervalFromScaled (5561109030671213/12500000000000000:ℚ) (3057770041791,3063058324732)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490)⟩,⟨powerIntervalFromScaled (107301087679786097/200000000000000000:ℚ) (4021397151609,4026742991068), powerIntervalFromScaled (147544201205302149/250000000000000000:ℚ) (4623334844566,4628539251355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (116170045684586097/200000000000000000:ℚ) (4516839003422,4522077207685), powerIntervalFromScaled (163450277437027149/250000000000000000:ℚ) (5370365278222,5375236379887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267)⟩,⟨powerIntervalFromScaled (73146329744246097/200000000000000000:ℚ) (2295741477394,2300673341794), powerIntervalFromScaled (109249563444627149/250000000000000000:ℚ) (2978757294981,2984022851852)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759)⟩,⟨powerIntervalFromScaled (518893614461127943/1000000000000000000:ℚ) (3829747523373,3835111684396), powerIntervalFromScaled (2209318477062607/3906250000000000:ℚ) (4344243550078,4349528715905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614)⟩,⟨powerIntervalFromScaled (542065438775627943/1000000000000000000:ℚ) (4082512411393,4087849576446), powerIntervalFromScaled (4765688689134589/7812500000000000:ℚ) (4852370909209,4857490616744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621)⟩,⟨powerIntervalFromScaled (329260928374927943/1000000000000000000:ℚ) (1968698358176,1973369868096), powerIntervalFromScaled (12324057716516481/31250000000000000:ℚ) (2563433658286,2568527439568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (266476378402762769/500000000000000000:ℚ) (3982499315225,3987849971640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (278087031445012769/500000000000000000:ℚ) (4238895763230,4244204704166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (282816993506567553/1000000000000000000:ℚ) (1576060420764,1580312805715), powerIntervalFromScaled (171385326733162769/500000000000000000:ℚ) (2087985778641,2092760801147)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920)⟩,⟨powerIntervalFromScaled (104654919377/250000000000:ℚ) (2797281275394,2802482921422), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612)⟩,⟨powerIntervalFromScaled (915519012597/2500000000000:ℚ) (2300113593065,2305048454217), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236)⟩,⟨powerIntervalFromScaled (417128873941/2500000000000:ℚ) (728279273150,731066839383), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (87463461192447851/250000000000000000:ℚ) (2151409408417,2156235379255), powerIntervalFromScaled (95241458183331531/200000000000000000:ℚ) (3377750294273,3383100917485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (59206452787497851/250000000000000000:ℚ) (1215662010747,1219403625962), powerIntervalFromScaled (84725505990071531/200000000000000000:ℚ) (2846372036695,2851592620770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (12887654672497851/250000000000000000:ℚ) (130630883527,131459893000), powerIntervalFromScaled (44697828984471531/200000000000000000:ℚ) (1116827924855,1120403885307)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851)⟩,⟨powerIntervalFromScaled (350818977850669097/1000000000000000000:ℚ) (2160097693310,2164930429122), powerIntervalFromScaled (214883333871128891/500000000000000000:ℚ) (2906919910496,2912162153472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9789098160704,9790059784242)⟩,⟨powerIntervalFromScaled (204366627011569097/1000000000000000000:ℚ) (979840388603,983165332547), powerIntervalFromScaled (158151588948328891/500000000000000000:ℚ) (1856393401559,1860957821922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885)⟩,⟨powerIntervalFromScaled (27694724547269097/1000000000000000000:ℚ) (52636205418,53040507660), powerIntervalFromScaled (65513935194278891/500000000000000000:ℚ) (511370602273,513592692219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851), powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937)⟩,⟨powerIntervalFromScaled (42746354230185387/125000000000000000:ℚ) (2080861932174,2085631057986), powerIntervalFromScaled (431391720234217087/1000000000000000000:ℚ) (2923014532179,2928262221329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9789098160704,9790059784242), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (19964996844310387/125000000000000000:ℚ) (683194030376,685872945018), powerIntervalFromScaled (284329480310817087/1000000000000000000:ℚ) (1588406500453,1592674072939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (108331719305217087/1000000000000000000:ℚ) (387153549160,388993697315)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741)⟩,⟨powerIntervalFromScaled (68220399097668281/200000000000000000:ℚ) (2073132085061,2077894772298), powerIntervalFromScaled (441244017985690799/1000000000000000000:ℚ) (3021191744236,3026469881308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702), powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (92923616997690799/1000000000000000000:ℚ) (309319080714,310891023523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903)⟩,⟨powerIntervalFromScaled (46451365576428177/125000000000000000:ℚ) (2349932342064,2354900499327), powerIntervalFromScaled (106680362394849217/250000000000000000:ℚ) (2876835725553,2882067439343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11828490130736,11837689587741)⟩,⟨powerIntervalFromScaled (16433612690953177/125000000000000000:ℚ) (513890672866,516120013320), powerIntervalFromScaled (51690323155674217/250000000000000000:ℚ) (996682537180,1000039777574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13049265868099217/250000000000000000:ℚ) (133034320702,133875023433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (189393833560154897/500000000000000000:ℚ) (2416621944875,2421632266828), powerIntervalFromScaled (436644223665811849/1000000000000000000:ℚ) (2975227516197,2980491987068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11828490130736,11837689587741), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (59130567296454897/500000000000000000:ℚ) (440151560153,442160873123), powerIntervalFromScaled (197168692485211849/1000000000000000000:ℚ) (929766827836,932993223440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48662659513611849/1000000000000000000:ℚ) (120064920258,120841738567)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123)⟩,⟨powerIntervalFromScaled (77624346693744327/200000000000000000:ℚ) (2504236564436,2509298210413), powerIntervalFromScaled (448732554868552079/1000000000000000000:ℚ) (3096497374327,3101795703735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754)⟩,⟨powerIntervalFromScaled (21332770021124327/200000000000000000:ℚ) (378464583389,380276020515), powerIntervalFromScaled (189212300579552079/1000000000000000000:ℚ) (875394275764,878509190400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47056320387752079/1000000000000000000:ℚ) (114311321061,115059153189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678)⟩,⟨powerIntervalFromScaled (15983003012720029/40000000000000000:ℚ) (2613082973659,2618202167176), powerIntervalFromScaled (231504973590121437/500000000000000000:ℚ) (3241686599528,3247016374137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (3868072793408029/40000000000000000:ℚ) (327890221629,329528521582), powerIntervalFromScaled (91456990053221437/500000000000000000:ℚ) (833095020534,836119809016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23700515811471437/500000000000000000:ℚ) (115538463302,116292512580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046)⟩,⟨powerIntervalFromScaled (413188177616340817/1000000000000000000:ℚ) (2744344166419,2749523981404), powerIntervalFromScaled (119890848348729721/250000000000000000:ℚ) (3412632752085,3417987419655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109)⟩,⟨powerIntervalFromScaled (88398472710040817/1000000000000000000:ℚ) (287533007418,289025016858), powerIntervalFromScaled (44573615397929721/250000000000000000:ℚ) (802495146102,805452787930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12429656766129721/250000000000000000:ℚ) (123895565011,124691456461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009)⟩,⟨powerIntervalFromScaled (107257591472317211/250000000000000000:ℚ) (2899636794289,2904876530091), powerIntervalFromScaled (49839894198945791/100000000000000000:ℚ) (3610493066300,3615860986130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (20444009676042211/250000000000000000:ℚ) (256573744413,257947956581), powerIntervalFromScaled (17537345844805791/100000000000000000:ℚ) (783334290298,786249022334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384), powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5402990508055791/100000000000000000:ℚ) (139923538938,140797410512)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10868232635112,10872422693642)⟩,⟨powerIntervalFromScaled (8942490038058861/20000000000000000:ℚ) (3080277175259,3085571383399), powerIntervalFromScaled (259745816910915223/500000000000000000:ℚ) (3836206388493,3841570155937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (1537113408806861/20000000000000000:ℚ) (234306930968,235593070503), powerIntervalFromScaled (87084882747415223/500000000000000000:ℚ) (775481194132,778378142568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30177363846365223/500000000000000000:ℚ) (164522682957,165511090034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10868232635112,10872422693642), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767)⟩,⟨powerIntervalFromScaled (233746224896076573/500000000000000000:ℚ) (3287702199164,3293039939710), powerIntervalFromScaled (542861014277317887/1000000000000000000:ℚ) (4091281167917,4096616978470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (36828773462576573/500000000000000000:ℚ) (220181483388,221410162751), powerIntervalFromScaled (174701343659017887/1000000000000000000:ℚ) (778946212331,781851021677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68712105860017887/1000000000000000000:ℚ) (198894480163,200034030196)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11369757697173,11376516915905)⟩,⟨powerIntervalFromScaled (490155166004062363/1000000000000000000:ℚ) (3523461276601,3528825368233), powerIntervalFromScaled (284262922841837539/500000000000000000:ℚ) (4377323510496,4382600438035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (72200962786162363/1000000000000000000:ℚ) (213840848435,215043308425), powerIntervalFromScaled (88492696671737539/500000000000000000:ℚ) (793889956121,796828410735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39560136700537539/500000000000000000:ℚ) (244475771473,245802499678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11369757697173,11376516915905), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191)⟩,⟨powerIntervalFromScaled (4121062218544579/8000000000000000:ℚ) (3789207920915,3794574188448), powerIntervalFromScaled (119300834393607779/200000000000000000:ℚ) (4696029753383,4701209030867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (580035244920579/8000000000000000:ℚ) (215156921119,216364845621), powerIntervalFromScaled (36207683683347779/200000000000000000:ℚ) (820627549471,823625181816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18319350302427779/200000000000000000:ℚ) (302878882114,304427436975)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11883453027341,11892950480266)⟩,⟨powerIntervalFromScaled (108488929797140489/200000000000000000:ℚ) (4086691287183,4092027810151), powerIntervalFromScaled (156703343862223693/250000000000000000:ℚ) (5049179157074,5054213462484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (14917124692160489/200000000000000000:ℚ) (224251935673,225497305483), powerIntervalFromScaled (46719070591723693/250000000000000000:ℚ) (859628396656,862710076373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585)⟩,⟨powerIntervalFromScaled (477192110760489/200000000000000000:ℚ) (1457533252,1476430978), powerIntervalFromScaled (26539601356073693/250000000000000000:ℚ) (375843759126,377646479244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11883453027341,11892950480266), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148)⟩,⟨powerIntervalFromScaled (28605472230448451/50000000000000000:ℚ) (4417747918311,4423014283923), powerIntervalFromScaled (659470227003698481/1000000000000000000:ℚ) (5438626873116,5443459623070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (3923084204433451/50000000000000000:ℚ) (241504398393,242819331651), powerIntervalFromScaled (194514257859198481/1000000000000000000:ℚ) (911511794615,914701293677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012)⟩,⟨powerIntervalFromScaled (782369231128451/50000000000000000:ℚ) (22831537816,23034949714), powerIntervalFromScaled (122821494442698481/1000000000000000000:ℚ) (465202612205,467288561605)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12409358530516,12421766379070)⟩,⟨powerIntervalFromScaled (4719884211402201/7812500000000000:ℚ) (4784293878630,4789440442000), powerIntervalFromScaled (347245465307603941/500000000000000000:ℚ) (5866297297286,5870861950405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (2629657103318179/31250000000000000:ℚ) (267538721074,268955247468), powerIntervalFromScaled (101983535349503941/500000000000000000:ℚ) (977039085990,980358617332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18103127690517,18152937755156)⟩,⟨powerIntervalFromScaled (484813147670027/15625000000000000:ℚ) (62157350479,62619600213), powerIntervalFromScaled (70800858183603941/500000000000000000:ℚ) (572854966972,575248974030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12409358530516,12421766379070), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301)⟩,⟨powerIntervalFromScaled (319284632743436737/500000000000000000:ℚ) (5188317393837,5193284547986), powerIntervalFromScaled (73189116311626589/100000000000000000:ℚ) (6334177877204,6338397248958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (45831755701486737/500000000000000000:ℚ) (303201888514,304751621130), powerIntervalFromScaled (21524893901586589/100000000000000000:ℚ) (1057103272638,1060573002199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18103127690517,18152937755156), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330)⟩,⟨powerIntervalFromScaled (24272404041986737/500000000000000000:ℚ) (119639767655,120414458148), powerIntervalFromScaled (16251424711616589/100000000000000000:ℚ) (700750478990,703472204999)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12947513438391,12963006887937)⟩,⟨powerIntervalFromScaled (33769927863886413/50000000000000000:ℚ) (5631872065349,5636589522992), powerIntervalFromScaled (154337221961028871/200000000000000000:ℚ) (6844313410255,6848099000619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (5051022728186413/50000000000000000:ℚ) (349532615317,351246309010), powerIntervalFromScaled (45674721668888871/200000000000000000:ℚ) (1152717073733,1156354608311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18978473015472,19034852388842)⟩,⟨powerIntervalFromScaled (3410700359361413/50000000000000000:ℚ) (196788725026,197919282382), powerIntervalFromScaled (37114755245188871/200000000000000000:ℚ) (850877197966,853940248021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12947513438391,12963006887937), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680)⟩,⟨powerIntervalFromScaled (714649385670042821/1000000000000000000:ℚ) (6117070687303,6121456776010), powerIntervalFromScaled (406945248246007473/500000000000000000:ℚ) (7398800842168,7402052177117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (112234671960342821/1000000000000000000:ℚ) (407728474462,409635482078), powerIntervalFromScaled (121677191577707473/500000000000000000:ℚ) (1265000338846,1268820194016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18978473015472,19034852388842), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933)⟩,⟨powerIntervalFromScaled (90051444544742821/1000000000000000000:ℚ) (295432720069,296953983632), powerIntervalFromScaled (105397269391957473/500000000000000000:ℚ) (1025253542926,1028664623584)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13497956333843,13516713591585)⟩,⟨powerIntervalFromScaled (189084398402877027/250000000000000000:ℚ) (6646079664959,6650040636867), powerIntervalFromScaled (858518618443493769/1000000000000000000:ℚ) (7999784557957,8002388545485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (31330127276627027/250000000000000000:ℚ) (479115049572,481242700690), powerIntervalFromScaled (260204155307993769/1000000000000000000:ℚ) (1395167561737,1399180615279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19876053973453,19939365099642)⟩,⟨powerIntervalFromScaled (28518110701452027/250000000000000000:ℚ) (417532556435,419470883769), powerIntervalFromScaled (238190344263893769/1000000000000000000:ℚ) (1225922769517,1229680893113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13497956333843,13516713591585), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (400239283175466191/500000000000000000:ℚ) (7221114012751,7224543369625), powerIntervalFromScaled (452792183307962769/500000000000000000:ℚ) (8649452143943,8651282445071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (139467714904412769/500000000000000000:ℚ) (1544516037479,1548728974127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19876053973453,19939365099642), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (133887301327462769/500000000000000000:ℚ) (1454949105487,1459044838679)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T25Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T25Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T25Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T25Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T25Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T25Pack4Fast.wy smallRowParametersB6T25Pack4Fast.wz smallRowParametersB6T25Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T26Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9016436273129/8000000000000:ℚ),(7504644273129/8000000000000:ℚ),(-327571/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211)⟩,⟨powerIntervalFromScaled (871306050287231/500000000000000000:ℚ) (920404723,932963503), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211), powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988)⟩,⟨powerIntervalFromScaled (859060256742388151/1000000000000000000:ℚ) (8007169289010,8009764902543), powerIntervalFromScaled (1073801773185330903/1000000000000000000:ℚ) (11096214969869,11097900774953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (709751995616688151/1000000000000000000:ℚ) (6055841544485,6060272638132), powerIntervalFromScaled (1003874949884030903/1000000000000000000:ℚ) (10056656916386,10056739895342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (753268041949588151/1000000000000000000:ℚ) (6606656667202,6610651498499), powerIntervalFromScaled (1049100922792830903/1000000000000000000:ℚ) (10725325481005,10726422359817)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988), powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771)⟩,⟨powerIntervalFromScaled (208110911016308469/200000000000000000:ℚ) (10597929080098,10598827965979), powerIntervalFromScaled (13523364833126213/12500000000000000:ℚ) (11218207919721,11220091427905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548)⟩,⟨powerIntervalFromScaled (174872567460768469/200000000000000000:ℚ) (8216693800221,8219047721621), powerIntervalFromScaled (11670326350464963/12500000000000000:ℚ) (9044075641186,9045400922148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (182214869457308469/200000000000000000:ℚ) (8726271772055,8728005782107), powerIntervalFromScaled (12211902099403713/12500000000000000:ℚ) (9664625153201,9665105954825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771), powerIntervalFromScaled (1154074879/5139494400:ℚ) (391156445985,397042828071)⟩,⟨powerIntervalFromScaled (211531142508166097/200000000000000000:ℚ) (10853327293158,10854625335058), powerIntervalFromScaled (1077424601696294781/1000000000000000000:ℚ) (11150946214842,11152720476602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2120669440597,2135879705828)⟩,⟨powerIntervalFromScaled (176754404953026097/200000000000000000:ℚ) (8346372690199,8348573111617), powerIntervalFromScaled (912217735765794781/1000000000000000000:ℚ) (8742297884231,8744011681571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1798493855379,1812769383566)⟩,⟨powerIntervalFromScaled (183216611398266097/200000000000000000:ℚ) (8796544351331,8798189413982), powerIntervalFromScaled (948805863303394781/1000000000000000000:ℚ) (9260007164654,9261045418998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (391156445985,397042828071), powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392)⟩,⟨powerIntervalFromScaled (52861961728324423/50000000000000000:ℚ) (10847084617975,10848372797675), powerIntervalFromScaled (269050271581027149/250000000000000000:ℚ) (11132452672018,11134197000448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2120669440597,2135879705828), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952)⟩,⟨powerIntervalFromScaled (43809513130524423/50000000000000000:ℚ) (8241829348345,8244153748439), powerIntervalFromScaled (225812446715727149/250000000000000000:ℚ) (8616850284911,8618721151634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1798493855379,1812769383566), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (45171193716614423/50000000000000000:ℚ) (8619280031034,8621147880679), powerIntervalFromScaled (233866836346177149/250000000000000000:ℚ) (9070181167349,9071472143065)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392), powerIntervalFromScaled (2356559423/8565824000:ℚ) (607764136784,615658637651)⟩,⟨powerIntervalFromScaled (1053490878471927943/1000000000000000000:ℚ) (10790950749454,10792150485129), powerIntervalFromScaled (535878516353037963/500000000000000000:ℚ) (11065361940600,11066998054923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2476379871613,2492359779293)⟩,⟨powerIntervalFromScaled (865820764307727943/1000000000000000000:ℚ) (8099523634334,8102013686746), powerIntervalFromScaled (445790666959737963/500000000000000000:ℚ) (8454488571542,8456558771590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (12954792221/25697472000:ℚ) (2262100569889,2277647485699)⟩,⟨powerIntervalFromScaled (887291993667127943/1000000000000000000:ℚ) (8395050341655,8397192383631), powerIntervalFromScaled (459374174116237963/500000000000000000:ℚ) (8834011227799,8835608532214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (607764136784,615658637651), powerIntervalFromScaled (3859665103/12848736000:ℚ) (735504953155,744404019681)⟩,⟨powerIntervalFromScaled (209292613878099541/200000000000000000:ℚ) (10685953107244,10686988557977), powerIntervalFromScaled (33255128559572731/31250000000000000:ℚ) (10951030113456,10952483189067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2476379871613,2492359779293), powerIntervalFromScaled (232871063/428291200:ℚ) (2665426631527,2681717146997)⟩,⟨powerIntervalFromScaled (170546351331779541/200000000000000000:ℚ) (7921020871997,7923713554840), powerIntervalFromScaled (13707852194116053/15625000000000000:ℚ) (8257140200842,8259446563836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/25697472000:ℚ) (2262100569889,2277647485699), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2515504912405,2531554408674)⟩,⟨powerIntervalFromScaled (173549606098239541/200000000000000000:ℚ) (8125913072396,8128372679103), powerIntervalFromScaled (14042663603059803/15625000000000000:ℚ) (8553849928649,8555798675344)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (735504953155,744404019681), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1020693679419767553/1000000000000000000:ℚ) (10303735456005,10304185726116), powerIntervalFromScaled (527069752342362769/500000000000000000:ℚ) (10800657738838,10801872738277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2665426631527,2681717146997), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (816576371144067553/1000000000000000000:ℚ) (7434548357977,7437763121968), powerIntervalFromScaled (430573668423762769/500000000000000000:ℚ) (8035644824356,8038208054946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2515504912405,2531554408674), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (816576371144067553/1000000000000000000:ℚ) (7434548357977,7437763121968), powerIntervalFromScaled (438069754379862769/500000000000000000:ℚ) (8241130920248,8243456142145)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753)⟩,⟨powerIntervalFromScaled (9476954824247/10000000000000:ℚ) (9244157445279,9245217019322), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754)⟩,⟨powerIntervalFromScaled (3650458767623/5000000000000:ℚ) (6311408048076,6315645420349), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205)⟩,⟨powerIntervalFromScaled (1382900593159/2000000000000:ℚ) (5828760755611,5833350808528), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782)⟩,⟨powerIntervalFromScaled (215422741499797851/250000000000000000:ℚ) (8043067197617,8045621963166), powerIntervalFromScaled (201115742248031531/200000000000000000:ℚ) (10081600109999,10081719768583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754), powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122)⟩,⟨powerIntervalFromScaled (160214074891297851/250000000000000000:ℚ) (5215524613559,5220477996513), powerIntervalFromScaled (157649154342131531/200000000000000000:ℚ) (7060245797864,7063830836068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (137945444696522851/250000000000000000:ℚ) (4190011398062,4195330080332), powerIntervalFromScaled (149916479754111531/200000000000000000:ℚ) (6559419241964,6563454192661)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782), powerIntervalFromScaled (310303069/513949440:ℚ) (3345634639314,3362558550829)⟩,⟨powerIntervalFromScaled (847116750352869097/1000000000000000000:ℚ) (7844832438883,7847609831633), powerIntervalFromScaled (471193029830728891/500000000000000000:ℚ) (9168488965539,9169649775720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5531775800040,5546889648332)⟩,⟨powerIntervalFromScaled (628683640602569097/1000000000000000000:ℚ) (5071234749989,5076258779700), powerIntervalFromScaled (360755626025178891/500000000000000000:ℚ) (6203187632226,6207508913437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6722758224899,6735071409124)⟩,⟨powerIntervalFromScaled (509865464523369097/1000000000000000000:ℚ) (3732659480152,3738027628087), powerIntervalFromScaled (316138436057828891/500000000000000000:ℚ) (5113694135552,5118697990285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3345634639314,3362558550829), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196)⟩,⟨powerIntervalFromScaled (102251286189447887/125000000000000000:ℚ) (7453655335159,7456850449278), powerIntervalFromScaled (928675832449817087/1000000000000000000:ℚ) (8974007590519,8975424404370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5531775800040,5546889648332), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183)⟩,⟨powerIntervalFromScaled (75591937364610387/125000000000000000:ℚ) (4791134498548,4796278426836), powerIntervalFromScaled (710061716377217087/1000000000000000000:ℚ) (6059708021148,6064136299429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6722758224899,6735071409124), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754)⟩,⟨powerIntervalFromScaled (56638089444972887/125000000000000000:ℚ) (3140734743789,3146043685083), powerIntervalFromScaled (590963473891317087/1000000000000000000:ℚ) (4632353308384,4637554687663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4681840056615,4698242083645)⟩,⟨powerIntervalFromScaled (158418415939588281/200000000000000000:ℚ) (7110703260239,7114240037024), powerIntervalFromScaled (918440298787490799/1000000000000000000:ℚ) (8829678300252,8831281139612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979)⟩,⟨powerIntervalFromScaled (117357080872908281/200000000000000000:ℚ) (4584519187449,4589736331342), powerIntervalFromScaled (704858824897690799/1000000000000000000:ℚ) (5994860187220,5999335206994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754), powerIntervalFromScaled (159992501/171316480:ℚ) (8620888977926,8626786446105)⟩,⟨powerIntervalFromScaled (79847528690388281/200000000000000000:ℚ) (2609855302230,2614972885829), powerIntervalFromScaled (552789812103190799/1000000000000000000:ℚ) (4201214534520,4206531057407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4681840056615,4698242083645), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653)⟩,⟨powerIntervalFromScaled (96197563567053177/125000000000000000:ℚ) (6817009544316,6820819793283), powerIntervalFromScaled (911833699897311849/1000000000000000000:ℚ) (8736914072293,8738634664668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (71887604133340677/125000000000000000:ℚ) (4451581875656,4456838986480), powerIntervalFromScaled (706113596176311849/1000000000000000000:ℚ) (6010479203844,6014943058670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8620888977926,8626786446105), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (43562274478440677/125000000000000000:ℚ) (2139224367561,2144040764423), powerIntervalFromScaled (517928807766211849/1000000000000000000:ℚ) (3819334461902,3824699223997)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010)⟩,⟨powerIntervalFromScaled (150132028536004327/200000000000000000:ℚ) (6573221158593,6577244438229), powerIntervalFromScaled (454494191633221437/500000000000000000:ℚ) (8697058195322,8698828940243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185)⟩,⟨powerIntervalFromScaled (113982409312504327/200000000000000000:ℚ) (4392946454494,4398219364385), powerIntervalFromScaled (357005489001971437/500000000000000000:ℚ) (6109078013855,6113470028251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487)⟩,⟨powerIntervalFromScaled (60142783806464327/200000000000000000:ℚ) (1724082100066,1728507572982), powerIntervalFromScaled (243264659955821437/500000000000000000:ℚ) (3485395619984,3490757056236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677)⟩,⟨powerIntervalFromScaled (735490760153240817/1000000000000000000:ℚ) (6379805168480,6383988111381), powerIntervalFromScaled (91002012263595791/100000000000000000:ℚ) (8711503657656,8713256255837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591)⟩,⟨powerIntervalFromScaled (571421568461840817/1000000000000000000:ℚ) (4409979287578,4415247724960), powerIntervalFromScaled (72871574852615791/100000000000000000:ℚ) (6294013522718,6298264565478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (256188671943040817/1000000000000000000:ℚ) (1363782369061,1367750528269), powerIntervalFromScaled (45909270925695791/100000000000000000:ℚ) (3201642242371,3206964309892)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7612142647074,7621719634614)⟩,⟨powerIntervalFromScaled (15443896156114861/20000000000000000:ℚ) (6850915004457,6854694608957), powerIntervalFromScaled (433520609041265223/500000000000000000:ℚ) (8116231762403,8118702553035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063)⟩,⟨powerIntervalFromScaled (12351659149216861/20000000000000000:ℚ) (4940773900391,4945856658601), powerIntervalFromScaled (351193042391115223/500000000000000000:ℚ) (5964117935004,5968614756899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12549571988258,12562773492857)⟩,⟨powerIntervalFromScaled (5561788439628861/20000000000000000:ℚ) (1537667603534,1541871852141), powerIntervalFromScaled (193806409298765223/500000000000000000:ℚ) (2499434212394,2504493162502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7612142647074,7621719634614), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191)⟩,⟨powerIntervalFromScaled (384815946724876573/500000000000000000:ℚ) (6817675454282,6821485103747), powerIntervalFromScaled (868470013081117887/1000000000000000000:ℚ) (8135805940416,8138254101450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161)⟩,⟨powerIntervalFromScaled (312614545276376573/500000000000000000:ℚ) (5030519878236,5035562767368), powerIntervalFromScaled (713269155879317887/1000000000000000000:ℚ) (6099794777316,6104193655082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12549571988258,12562773492857), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580)⟩,⟨powerIntervalFromScaled (130320383005426573/500000000000000000:ℚ) (1398593728162,1402611619751), powerIntervalFromScaled (374727078962717887/1000000000000000000:ℚ) (2378816526471,2383803280362)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8591103280905,8597117491682)⟩,⟨powerIntervalFromScaled (768095108426362363/1000000000000000000:ℚ) (6797768773094,6801596303074), powerIntervalFromScaled (435454588694587539/500000000000000000:ℚ) (8169256412960,8171665743398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743)⟩,⟨powerIntervalFromScaled (634657724120262363/1000000000000000000:ℚ) (5141889084739,5146879258193), powerIntervalFromScaled (362961313552637539/500000000000000000:ℚ) (6258751526235,6263030066515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13816011713430,13836702795316)⟩,⟨powerIntervalFromScaled (244136578062962363/1000000000000000000:ℚ) (1270953156893,1274782259715), powerIntervalFromScaled (181405751554987539/500000000000000000:ℚ) (2268974847099,2273888099241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8591103280905,8597117491682), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517)⟩,⟨powerIntervalFromScaled (6140785391883779/8000000000000000:ℚ) (6791335695877,6795168986008), powerIntervalFromScaled (174873922718967779/200000000000000000:ℚ) (8216786960669,8219140772861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901)⟩,⟨powerIntervalFromScaled (5165871328376579/8000000000000000:ℚ) (5273700333082,5278623577112), powerIntervalFromScaled (148072483157927779/200000000000000000:ℚ) (6441721425995,6445854175140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13816011713430,13836702795316), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (1828730506335779/8000000000000000:ℚ) (1154325030065,1157965284785), powerIntervalFromScaled (70375754068467779/200000000000000000:ℚ) (2169650872183,2174490987540)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9634200312263,9635854952553)⟩,⟨powerIntervalFromScaled (153630840351400489/200000000000000000:ℚ) (6798533895505,6802360739807), powerIntervalFromScaled (219715433311598693/250000000000000000:ℚ) (8278618110262,8280899101318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703)⟩,⟨powerIntervalFromScaled (131717140368400489/200000000000000000:ℚ) (5427958389326,5432797215932), powerIntervalFromScaled (189189253739748693/250000000000000000:ℚ) (6651472156315,6655428470216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15148057187954,15177209250170)⟩,⟨powerIntervalFromScaled (42803754399060489/200000000000000000:ℚ) (1048276574092,1051730192208), powerIntervalFromScaled (85485250677498693/250000000000000000:ℚ) (2080596380841,2085365286158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9634200312263,9635854952553), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500)⟩,⟨powerIntervalFromScaled (38484603338688451/50000000000000000:ℚ) (6818455281629,6822264228915), powerIntervalFromScaled (884395498511498481/1000000000000000000:ℚ) (8354988179197,8357178298048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490)⟩,⟨powerIntervalFromScaled (33663068408738451/50000000000000000:ℚ) (5605819498245,5610553070202), powerIntervalFromScaled (775010633479198481/1000000000000000000:ℚ) (6887493597247,6891239867125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15148057187954,15177209250170), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (10021607763818451/50000000000000000:ℚ) (952366595878,955637944999), powerIntervalFromScaled (333009810942398481/1000000000000000000:ℚ) (2001577081724,2006278149281)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10738469663865,10742012327183)⟩,⟨powerIntervalFromScaled (24128768257755679/31250000000000000:ℚ) (6849951647724,6853732126307), powerIntervalFromScaled (445532069133153941/500000000000000000:ℚ) (8447314656245,8449393559660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093)⟩,⟨powerIntervalFromScaled (21555530542411929/31250000000000000:ℚ) (5808136231631,5812740090701), powerIntervalFromScaled (397553012329403941/500000000000000000:ℚ) (7150320811658,7153819329382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709)⟩,⟨powerIntervalFromScaled (5870128562361929/31250000000000000:ℚ) (866149327089,869244803918), powerIntervalFromScaled (162548167507953941/500000000000000000:ℚ) (1932376454772,1937014379287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10738469663865,10742012327183), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917)⟩,⟨powerIntervalFromScaled (387808150862636737/500000000000000000:ℚ) (6895369497915,6899108553282), powerIntervalFromScaled (89898004978136589/100000000000000000:ℚ) (8557325304430,8559269772492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093), powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467)⟩,⟨powerIntervalFromScaled (354074010435136737/500000000000000000:ℚ) (6035830424507,6040276031664), powerIntervalFromScaled (81705705226116589/100000000000000000:ℚ) (7440951709487,7444159896146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (88133396021236737/500000000000000000:ℚ) (789178712701,792106604877), powerIntervalFromScaled (31821128015496589/100000000000000000:ℚ) (1872799556826,1877380226152)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11905476504585,11915093696006)⟩,⟨powerIntervalFromScaled (39009493823541413/50000000000000000:ℚ) (6954934546665,6958618615693), powerIntervalFromScaled (181597415200008871/200000000000000000:ℚ) (8683046071543,8684834385445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559)⟩,⟨powerIntervalFromScaled (36419473015776413/50000000000000000:ℚ) (6289891036518,6294145308909), powerIntervalFromScaled (168175423508288871/200000000000000000:ℚ) (7760442500621,7763312463474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021)⟩,⟨powerIntervalFromScaled (8285593238466413/50000000000000000:ℚ) (721013234088,723783572400), powerIntervalFromScaled (62472989784708871/200000000000000000:ℚ) (1822676749587,1827207109798)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11905476504585,11915093696006), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12207347820132,12218625209537)⟩,⟨powerIntervalFromScaled (816616803984342821/1000000000000000000:ℚ) (7435086913323,7438301124435), powerIntervalFromScaled (883120990351411909/1000000000000000000:ℚ) (8337379356093,8339590518093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713)⟩,⟨powerIntervalFromScaled (772948840166742821/1000000000000000000:ℚ) (6860704113296,6864474824657), powerIntervalFromScaled (831605990818811909/1000000000000000000:ℚ) (7635586974204,7638591438807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18387330983035,18439252749118)⟩,⟨powerIntervalFromScaled (194554050026242821/1000000000000000000:ℚ) (911784605905,914974660271), powerIntervalFromScaled (272594070425811909/1000000000000000000:ℚ) (1493418086946,1497565117447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12207347820132,12218625209537), powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111)⟩,⟨powerIntervalFromScaled (205067921905380643/250000000000000000:ℚ) (7483820005874,7486983953068), powerIntervalFromScaled (443953529158957473/500000000000000000:ℚ) (8403565260528,8405697048189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671)⟩,⟨powerIntervalFromScaled (196233970116380643/250000000000000000:ℚ) (7016916408645,7020542471276), powerIntervalFromScaled (422241990873807473/500000000000000000:ℚ) (7809189484447,7812006137274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18387330983035,18439252749118), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (47652672418080643/250000000000000000:ℚ) (884875339493,888010040193), powerIntervalFromScaled (134954371013807473/500000000000000000:ℚ) (1471944602763,1476063179825)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12823286945639,12838058714544)⟩,⟨powerIntervalFromScaled (206050770328902027/250000000000000000:ℚ) (7536352331295,7539461578307), powerIntervalFromScaled (89296956538101169/100000000000000000:ℚ) (8473753972297,8475800755780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671), powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899)⟩,⟨powerIntervalFromScaled (199349911545027027/250000000000000000:ℚ) (7180516527039,7183985669603), powerIntervalFromScaled (85783534879311169/100000000000000000:ℚ) (7990471892397,7993086425965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19153072463106,19210784986553)⟩,⟨powerIntervalFromScaled (46732613528677027/250000000000000000:ℚ) (859992975855,863075428858), powerIntervalFromScaled (26748733539021169/100000000000000000:ℚ) (1452666189100,1456758831782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12823286945639,12838058714544), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13137369597787,13153976702011)⟩,⟨powerIntervalFromScaled (165682432337895051/200000000000000000:ℚ) (7592723902086,7595773857981), powerIntervalFromScaled (898309573974093769/1000000000000000000:ℚ) (8547989979543,8549945935929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344)⟩,⟨powerIntervalFromScaled (162068363871235051/200000000000000000:ℚ) (7351653600946,7354952784199), powerIntervalFromScaled (871661628629093769/1000000000000000000:ℚ) (8179584221766,8181981522940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19153072463106,19210784986553), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36702926850275051/200000000000000000:ℚ) (837100322413,840133777010), powerIntervalFromScaled (265331022227393769/1000000000000000000:ℚ) (1435566216331,1439635542672)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13137369597787,13153976702011), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13455537420735,13474039385596)⟩,⟨powerIntervalFromScaled (416450042835366191/500000000000000000:ℚ) (7652976215300,7655962124352), powerIntervalFromScaled (14123877014105027/15625000000000000:ℚ) (8626319156486,8628178259836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722)⟩,⟨powerIntervalFromScaled (411882028429066191/500000000000000000:ℚ) (7530480204176,7533595592191), powerIntervalFromScaled (27686385469694429/31250000000000000:ℚ) (8376679628882,8378843751409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806)⟩,⟨powerIntervalFromScaled (90182249574866191/500000000000000000:ℚ) (816162339256,819150178552), powerIntervalFromScaled (8232529829713179/31250000000000000:ℚ) (1420630424547,1424679142226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13455537420735,13474039385596), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (454913128963362769/500000000000000000:ℚ) (8708788764146,8710544775505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (450372479787462769/500000000000000000:ℚ) (8581914316755,8583828453909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (130909132656212769/500000000000000000:ℚ) (1407847031293,1411877928189)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T26Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T26Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (138678355774655673/200000000000000000:ℚ) (5852719500891,5857293382203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167256431166395673/200000000000000000:ℚ) (7698481426003,7701418505712)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198)⟩,⟨powerIntervalFromScaled (444246791121388151/1000000000000000000:ℚ) (3051317509132,3056604048893), powerIntervalFromScaled (124419645803431719/200000000000000000:ℚ) (4993709801160,4998769327640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240)⟩,⟨powerIntervalFromScaled (763661606117188151/1000000000000000000:ℚ) (6740442937194,6744321482845), powerIntervalFromScaled (185066253451471719/200000000000000000:ℚ) (8926765093462,8928243172864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (553688119057688151/1000000000000000000:ℚ) (4211206161486,4216520721756), powerIntervalFromScaled (150504269650231719/200000000000000000:ℚ) (6597077928409,6601080934955)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030)⟩,⟨powerIntervalFromScaled (530303720815782913/1000000000000000000:ℚ) (3953573356356,3958927235985), powerIntervalFromScaled (75985328176189613/125000000000000000:ℚ) (4827655510856,4832785130428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1359786819729,1372347353960)⟩,⟨powerIntervalFromScaled (854905968222782913/1000000000000000000:ℚ) (7950584653610,7953244177994), powerIntervalFromScaled (115843647742414613/125000000000000000:ℚ) (8946783720003,8948235882970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (626368455961382913/1000000000000000000:ℚ) (5043936808288,5048973535475), powerIntervalFromScaled (89666573868789613/125000000000000000:ℚ) (6150699748264,6155060738232)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4759931367143,4776242863959)⟩,⟨powerIntervalFromScaled (279320271850871109/500000000000000000:ℚ) (4266425263293,4271728355943), powerIntervalFromScaled (59560325350206269/100000000000000000:ℚ) (4685657233604,4690840197614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1359786819729,1372347353960), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1497486838581,1510647667670)⟩,⟨powerIntervalFromScaled (442600031665321109/500000000000000000:ℚ) (8366110236246,8368287035995), powerIntervalFromScaled (91981270348306269/100000000000000000:ℚ) (8848987293544,8850565443486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113)⟩,⟨powerIntervalFromScaled (323649706243171109/500000000000000000:ℚ) (5292415375543,5297328724567), powerIntervalFromScaled (69171829646516269/100000000000000000:ℚ) (5832066141459,5836653971837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4759931367143,4776242863959), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (596014257849930903/1000000000000000000:ℚ) (4690388338321,4695569624984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1497486838581,1510647667670), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (177852647069367291/200000000000000000:ℚ) (8422349744321,8424458865848), powerIntervalFromScaled (922258710706130903/1000000000000000000:ℚ) (8883434369480,8884968321413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (128389502468387291/200000000000000000:ℚ) (5228521855643,5233468586834), powerIntervalFromScaled (684738665483430903/1000000000000000000:ℚ) (5746176349022,5750821040838)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782)⟩,⟨powerIntervalFromScaled (112234905016088469/200000000000000000:ℚ) (4294766829058,4300063630356), powerIntervalFromScaled (593928593052570461/1000000000000000000:ℚ) (4666395709383,4671585430336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (232871063/513949440:ℚ) (1794499859730,1808762216698)⟩,⟨powerIntervalFromScaled (178070774537768469/200000000000000000:ℚ) (8437465848653,8439556686148), powerIntervalFromScaled (921777485728870461/1000000000000000000:ℚ) (8876653940674,8878196607774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (126714525589308469/200000000000000000:ℚ) (5129032881495,5134029321301), powerIntervalFromScaled (674776253859170461/1000000000000000000:ℚ) (5624282174731,5629004345122)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5167678575819,5183423723734)⟩,⟨powerIntervalFromScaled (567034264745963691/1000000000000000000:ℚ) (4360532585148,4365813740049), powerIntervalFromScaled (29186870579139277/50000000000000000:ℚ) (4549722431410,4554950586477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1794499859730,1808762216698), powerIntervalFromScaled (232871063/503872000:ℚ) (1873293393233,1887808114184)⟩,⟨powerIntervalFromScaled (896595825700963691/1000000000000000000:ℚ) (8524143380929,8526128616185), powerIntervalFromScaled (45637785628159277/50000000000000000:ℚ) (8749841563978,8751545832141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4486530999978,4503132970227)⟩,⟨powerIntervalFromScaled (635063340096663691/1000000000000000000:ℚ) (5146697431243,5151685248975), powerIntervalFromScaled (32810965701544277/50000000000000000:ℚ) (5399449397601,5404304312501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5167678575819,5183423723734), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787)⟩,⟨powerIntervalFromScaled (141233657537222319/250000000000000000:ℚ) (4336931355672,4342218293076), powerIntervalFromScaled (7263695362213713/12500000000000000:ℚ) (4519631044378,4524868408916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/503872000:ℚ) (1873293393233,1887808114184), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548)⟩,⟨powerIntervalFromScaled (223692078393197319/250000000000000000:ℚ) (8498737012061,8500753334359), powerIntervalFromScaled (11381676840446213/12500000000000000:ℚ) (8718703386464,8720446927140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4486530999978,4503132970227), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (157118122601472319/250000000000000000:ℚ) (5068743182765,5073768380314), powerIntervalFromScaled (8115129832014963/12500000000000000:ℚ) (5315288914810,5320190039193)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5335845838464,5351313586838)⟩,⟨powerIntervalFromScaled (112445727332826097/200000000000000000:ℚ) (4306574120774,4311868220482), powerIntervalFromScaled (577855512757554623/1000000000000000000:ℚ) (4482810702081,4488058937928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548), powerIntervalFromScaled (12342166339/25697472000:ℚ) (2036372185047,2051361244945)⟩,⟨powerIntervalFromScaled (178444774170686097/200000000000000000:ℚ) (8463403754011,8465463125840), powerIntervalFromScaled (907603890241854623/1000000000000000000:ℚ) (8677685727090,8679480753308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4745743821143,4762072206614)⟩,⟨powerIntervalFromScaled (124230554937306097/200000000000000000:ℚ) (4982610762386,4987675227913), powerIntervalFromScaled (641479817684454623/1000000000000000000:ℚ) (5222949973910,5227899562467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5335845838464,5351313586838), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524)⟩,⟨powerIntervalFromScaled (558923007531283751/1000000000000000000:ℚ) (4269581566297,4274883971849), powerIntervalFromScaled (574024700536494781/1000000000000000000:ℚ) (4439400923377,4444661409464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/25697472000:ℚ) (2036372185047,2051361244945), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2120669440597,2135879705828)⟩,⟨powerIntervalFromScaled (888968748500883751/1000000000000000000:ℚ) (8418269662511,8420383712425), powerIntervalFromScaled (903972065878194781/1000000000000000000:ℚ) (8626932579403,8628790920162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4745743821143,4762072206614), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4878298122583,4894461186184)⟩,⟨powerIntervalFromScaled (613110600465283751/1000000000000000000:ℚ) (4888517451307,4893622332185), powerIntervalFromScaled (633034902268594781/1000000000000000000:ℚ) (5122665691048,5127665216956)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490)⟩,⟨powerIntervalFromScaled (27318924412834423/50000000000000000:ℚ) (4130121689195,4135451171390), powerIntervalFromScaled (143303702332302149/250000000000000000:ℚ) (4430240576818,4435503569084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2120669440597,2135879705828), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952)⟩,⟨powerIntervalFromScaled (43809513130524423/50000000000000000:ℚ) (8241829348345,8244153748439), powerIntervalFromScaled (225812446715727149/250000000000000000:ℚ) (8616850284911,8618721151634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4878298122583,4894461186184), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (29536163914034423/50000000000000000:ℚ) (4629599088754,4634801395345), powerIntervalFromScaled (156871729666077149/250000000000000000:ℚ) (5057118586901,5062149209477)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5768998690310,5783641429285)⟩,⟨powerIntervalFromScaled (536692599308527943/1000000000000000000:ℚ) (4023449666813,4028795236812), powerIntervalFromScaled (280853616499637963/500000000000000000:ℚ) (4300732503254,4306027945472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2476379871613,2492359779293)⟩,⟨powerIntervalFromScaled (865820764307727943/1000000000000000000:ℚ) (8099523634334,8102013686746), powerIntervalFromScaled (445790666959737963/500000000000000000:ℚ) (8454488571542,8456558771590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5428266572979,5443571436455)⟩,⟨powerIntervalFromScaled (570699598591527943/1000000000000000000:ℚ) (4401830269874,4407100859028), powerIntervalFromScaled (303064927540237963/500000000000000000:ℚ) (4807304557081,4812442199916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5768998690310,5783641429285), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759)⟩,⟨powerIntervalFromScaled (104948068716539541/200000000000000000:ℚ) (3893042192200,3898401815534), powerIntervalFromScaled (17126270579803981/31250000000000000:ℚ) (4148516006003,4153842305033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2476379871613,2492359779293), powerIntervalFromScaled (232871063/428291200:ℚ) (2665426631527,2681717146997)⟩,⟨powerIntervalFromScaled (170546351331779541/200000000000000000:ℚ) (7921020871997,7923713554840), powerIntervalFromScaled (13707852194116053/15625000000000000:ℚ) (8257140200842,8259446563836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5428266572979,5443571436455), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614)⟩,⟨powerIntervalFromScaled (109582433579439541/200000000000000000:ℚ) (4147093148859,4152419698367), powerIntervalFromScaled (4547764611615839/7812500000000000:ℚ) (4531221899720,4536455751355)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (266476378402762769/500000000000000000:ℚ) (3982499315225,3987849971640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2665426631527,2681717146997), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (816576371144067553/1000000000000000000:ℚ) (7434548357977,7437763121968), powerIntervalFromScaled (430573668423762769/500000000000000000:ℚ) (8035644824356,8038208054946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5715159371102,5729913034614), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (278087031445012769/500000000000000000:ℚ) (4238895763230,4244204704166)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920)⟩,⟨powerIntervalFromScaled (104654919377/250000000000:ℚ) (2797281275394,2802482921422), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754)⟩,⟨powerIntervalFromScaled (3650458767623/5000000000000:ℚ) (6311408048076,6315645420349), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612)⟩,⟨powerIntervalFromScaled (915519012597/2500000000000:ℚ) (2300113593065,2305048454217), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7480485277146,7490498843518)⟩,⟨powerIntervalFromScaled (97753346181397851/250000000000000000:ℚ) (2531578798114,2536655537756), powerIntervalFromScaled (90015477985473903/200000000000000000:ℚ) (3110083214905,3115384900831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4451885792833,4468519190532)⟩,⟨powerIntervalFromScaled (173302837506047851/250000000000000000:ℚ) (5850491618960,5855067010078), powerIntervalFromScaled (152423174144273903/200000000000000000:ℚ) (6720492502828,6724388636540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8300234204047,8307363277385)⟩,⟨powerIntervalFromScaled (77331735334722851/250000000000000000:ℚ) (1796801235871,1801304840311), powerIntervalFromScaled (79499525792213903/200000000000000000:ℚ) (2593231420917,2598340620350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7480485277146,7490498843518), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (4591338614167537/12500000000000000:ℚ) (2310223467721,2315165212013), powerIntervalFromScaled (87220275585351531/200000000000000000:ℚ) (2969817766154,2975080560759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4451885792833,4468519190532), powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122)⟩,⟨powerIntervalFromScaled (8228869299110037/12500000000000000:ℚ) (5424628936424,5429469653196), powerIntervalFromScaled (147792265271611531/200000000000000000:ℚ) (6423894912616,6428042202473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8300234204047,8307363277385), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (3178488193920037/12500000000000000:ℚ) (1348936226798,1352882783598), powerIntervalFromScaled (70825297047331531/200000000000000000:ℚ) (2189956307610,2194811904730)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851)⟩,⟨powerIntervalFromScaled (350818977850669097/1000000000000000000:ℚ) (2160097693310,2164930429122), powerIntervalFromScaled (214883333871128891/500000000000000000:ℚ) (2906919910496,2912162153472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5531775800040,5546889648332)⟩,⟨powerIntervalFromScaled (628683640602569097/1000000000000000000:ℚ) (5071234749989,5076258779700), powerIntervalFromScaled (360755626025178891/500000000000000000:ℚ) (6203187632226,6207508913437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9789098160704,9790059784242)⟩,⟨powerIntervalFromScaled (204366627011569097/1000000000000000000:ℚ) (979840388603,983165332547), powerIntervalFromScaled (158151588948328891/500000000000000000:ℚ) (1856393401559,1860957821922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851), powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937)⟩,⟨powerIntervalFromScaled (42746354230185387/125000000000000000:ℚ) (2080861932174,2085631057986), powerIntervalFromScaled (431391720234217087/1000000000000000000:ℚ) (2923014532179,2928262221329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5531775800040,5546889648332), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183)⟩,⟨powerIntervalFromScaled (75591937364610387/125000000000000000:ℚ) (4791134498548,4796278426836), powerIntervalFromScaled (710061716377217087/1000000000000000000:ℚ) (6059708021148,6064136299429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9789098160704,9790059784242), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (19964996844310387/125000000000000000:ℚ) (683194030376,685872945018), powerIntervalFromScaled (284329480310817087/1000000000000000000:ℚ) (1588406500453,1592674072939)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741)⟩,⟨powerIntervalFromScaled (68220399097668281/200000000000000000:ℚ) (2073132085061,2077894772298), powerIntervalFromScaled (441244017985690799/1000000000000000000:ℚ) (3021191744236,3026469881308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979)⟩,⟨powerIntervalFromScaled (117357080872908281/200000000000000000:ℚ) (4584519187449,4589736331342), powerIntervalFromScaled (704858824897690799/1000000000000000000:ℚ) (5994860187220,5999335206994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903)⟩,⟨powerIntervalFromScaled (46451365576428177/125000000000000000:ℚ) (2349932342064,2354900499327), powerIntervalFromScaled (106680362394849217/250000000000000000:ℚ) (2876835725553,2882067439343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7060995937470,7072328613804)⟩,⟨powerIntervalFromScaled (76000624865165677/125000000000000000:ℚ) (4829077373137,4834206427467), powerIntervalFromScaled (168320003308724217/250000000000000000:ℚ) (5606046618213,5610780050451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11828490130736,11837689587741)⟩,⟨powerIntervalFromScaled (16433612690953177/125000000000000000:ℚ) (513890672866,516120013320), powerIntervalFromScaled (51690323155674217/250000000000000000:ℚ) (996682537180,1000039777574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (189393833560154897/500000000000000000:ℚ) (2416621944875,2421632266828), powerIntervalFromScaled (436644223665811849/1000000000000000000:ℚ) (2975227516197,2980491987068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7060995937470,7072328613804), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (302695152179754897/500000000000000000:ℚ) (4798725993920,4803866981213), powerIntervalFromScaled (673918111811811849/1000000000000000000:ℚ) (5613821205458,5618549846851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11828490130736,11837689587741), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (59130567296454897/500000000000000000:ℚ) (440151560153,442160873123), powerIntervalFromScaled (197168692485211849/1000000000000000000:ℚ) (929766827836,932993223440)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123)⟩,⟨powerIntervalFromScaled (77624346693744327/200000000000000000:ℚ) (2504236564436,2509298210413), powerIntervalFromScaled (448732554868552079/1000000000000000000:ℚ) (3096497374327,3101795703735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7729281126240,7738460881938)⟩,⟨powerIntervalFromScaled (120885732517444327/200000000000000000:ℚ) (4787578496568,4792723796445), powerIntervalFromScaled (676214212960852079/1000000000000000000:ℚ) (5641825070181,5646536325171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754)⟩,⟨powerIntervalFromScaled (21332770021124327/200000000000000000:ℚ) (378464583389,380276020515), powerIntervalFromScaled (189212300579552079/1000000000000000000:ℚ) (875394275764,878509190400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678)⟩,⟨powerIntervalFromScaled (15983003012720029/40000000000000000:ℚ) (2613082973659,2618202167176), powerIntervalFromScaled (231504973590121437/500000000000000000:ℚ) (3241686599528,3247016374137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7729281126240,7738460881938), powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185)⟩,⟨powerIntervalFromScaled (24205781814692029/40000000000000000:ℚ) (4795876338000,4801018431322), powerIntervalFromScaled (340094745108221437/500000000000000000:ℚ) (5690412737633,5695093346537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (3868072793408029/40000000000000000:ℚ) (327890221629,329528521582), powerIntervalFromScaled (91456990053221437/500000000000000000:ℚ) (833095020534,836119809016)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046)⟩,⟨powerIntervalFromScaled (413188177616340817/1000000000000000000:ℚ) (2744344166419,2749523981404), powerIntervalFromScaled (119890848348729721/250000000000000000:ℚ) (3412632752085,3417987419655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185), powerIntervalFromScaled (232871063/251936000:ℚ) (8430258505476,8436894900500)⟩,⟨powerIntervalFromScaled (607561095270940817/1000000000000000000:ℚ) (4823920272003,4829051373560), powerIntervalFromScaled (171466000946254721/250000000000000000:ℚ) (5759997228150,5764632895745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109)⟩,⟨powerIntervalFromScaled (88398472710040817/1000000000000000000:ℚ) (287533007418,289025016858), powerIntervalFromScaled (44573615397929721/250000000000000000:ℚ) (802495146102,805452787930)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10500051178251,10502423438783)⟩,⟨powerIntervalFromScaled (110321735452967211/250000000000000000:ℚ) (3021621717050,3026899977122), powerIntervalFromScaled (238327218633600669/500000000000000000:ℚ) (3382391265674,3387742457155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8430258505476,8436894900500), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8610637315804,8616575017929)⟩,⟨powerIntervalFromScaled (157467945974317211/250000000000000000:ℚ) (5085262034162,5090279455782), powerIntervalFromScaled (335756155220850669/500000000000000000:ℚ) (5584526759667,5589273370829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243)⟩,⟨powerIntervalFromScaled (26333388691467211/250000000000000000:ℚ) (371579155304,373367633870), powerIntervalFromScaled (76814476862900669/500000000000000000:ℚ) (645416756061,648001291427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10500051178251,10502423438783), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009)⟩,⟨powerIntervalFromScaled (450127837022316853/1000000000000000000:ℚ) (3110593209501,3115895019739), powerIntervalFromScaled (48627754788645791/100000000000000000:ℚ) (3482757273452,3488118503266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8610637315804,8616575017929), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591)⟩,⟨powerIntervalFromScaled (632797739964116853/1000000000000000000:ℚ) (5119858256211,5124859139185), powerIntervalFromScaled (67521893413115791/100000000000000000:ℚ) (5629680968648,5634399788327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (102873509837216853/1000000000000000000:ℚ) (358952254792,360698142937), powerIntervalFromScaled (15217145064795791/100000000000000000:ℚ) (636478484566,639040223282)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10744748231459,10748322051672)⟩,⟨powerIntervalFromScaled (9190691321998861/20000000000000000:ℚ) (3206151281993,3211474253672), powerIntervalFromScaled (99292978535032331/200000000000000000:ℚ) (3590014492005,3595381789087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8977580298569,8982043500931)⟩,⟨powerIntervalFromScaled (12723248423480861/20000000000000000:ℚ) (5159733557356,5164714955459), powerIntervalFromScaled (135871868727112331/200000000000000000:ℚ) (5680255415482,5684942481155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663)⟩,⟨powerIntervalFromScaled (2016836558016861/20000000000000000:ℚ) (348628799057,350339384311), powerIntervalFromScaled (30228604869632331/200000000000000000:ℚ) (630195351297,632740955476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10744748231459,10748322051672), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10868232635112,10872422693642)⟩,⟨powerIntervalFromScaled (234754915693970237/500000000000000000:ℚ) (3308478705970,3313819734599), powerIntervalFromScaled (253609470034765223/500000000000000000:ℚ) (3704348858985,3709717480213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8977580298569,8982043500931), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063)⟩,⟨powerIntervalFromScaled (319984143472920237/500000000000000000:ℚ) (5204955210714,5209913968104), powerIntervalFromScaled (341967866679265223/500000000000000000:ℚ) (5736321537125,5740972633973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (49620499962670237/500000000000000000:ℚ) (340562076277,342244765235), powerIntervalFromScaled (75272972962815223/500000000000000000:ℚ) (626556584763,629092803083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10868232635112,10872422693642), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10992475146322,10997291814739)⟩,⟨powerIntervalFromScaled (240028139297476573/500000000000000000:ℚ) (3417765216319,3423120434945), powerIntervalFromScaled (518542107407514853/1000000000000000000:ℚ) (3825952704267,3831317089126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9352792880019,9355677178215)⟩,⟨powerIntervalFromScaled (322108871123676573/500000000000000000:ℚ) (5255594939898,5260527664478), powerIntervalFromScaled (688950249009514853/1000000000000000000:ℚ) (5797954920090,5802565555254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459)⟩,⟨powerIntervalFromScaled (49036730861476573/500000000000000000:ℚ) (334716561723,336378861397), powerIntervalFromScaled (150382436789214853/1000000000000000000:ℚ) (625561277055,628094922699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10992475146322,10997291814739), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767)⟩,⟨powerIntervalFromScaled (491176499308229073/1000000000000000000:ℚ) (3534207258174,3539571990585), powerIntervalFromScaled (530436763156317887/1000000000000000000:ℚ) (3955024510527,3960378235788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9352792880019,9355677178215), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161)⟩,⟨powerIntervalFromScaled (648913140068829073/1000000000000000000:ℚ) (5311728952082,5316631988511), powerIntervalFromScaled (694404989786617887/1000000000000000000:ℚ) (5865235313424,5869800689976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (97341596441229073/1000000000000000000:ℚ) (331068700459,332718200771), powerIntervalFromScaled (150654670864517887/1000000000000000000:ℚ) (627218688937,629756617388)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767), powerIntervalFromScaled (108238523971/102789888000:ℚ) (11180261760952,11186037898500)⟩,⟨powerIntervalFromScaled (509203067744562363/1000000000000000000:ℚ) (3725567236238,3730935532229), powerIntervalFromScaled (265169787653921607/500000000000000000:ℚ) (3953964421249,3959318259354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161), powerIntervalFromScaled (50533020671/51394944000:ℚ) (9639645239160,9641275711401)⟩,⟨powerIntervalFromScaled (663679286454462363/1000000000000000000:ℚ) (5489484125960,5494287489932), powerIntervalFromScaled (343868178364721607/500000000000000000:ℚ) (5783015861469,5787636392029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785)⟩,⟨powerIntervalFromScaled (109390269416062363/1000000000000000000:ℚ) (392700468784,394558796052), powerIntervalFromScaled (69399561483821607/500000000000000000:ℚ) (556344165228,558692999665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (108238523971/102789888000:ℚ) (11180261760952,11186037898500), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11243237042963,11249338242539)⟩,⟨powerIntervalFromScaled (128821873919179431/250000000000000000:ℚ) (3790872999076,3796239192497), powerIntervalFromScaled (13415667331656653/25000000000000000:ℚ) (4022726865081,4028072530146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50533020671/51394944000:ℚ) (9639645239160,9641275711401), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9736301629969,9737500738635)⟩,⟨powerIntervalFromScaled (166617811516779431/250000000000000000:ℚ) (5523301363119,5528084806527), powerIntervalFromScaled (17267208636136653/25000000000000000:ℚ) (5819366445411,5823962800135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060)⟩,⟨powerIntervalFromScaled (27365549806154431/250000000000000000:ℚ) (393078294101,394937855440), powerIntervalFromScaled (3478900600319153/25000000000000000:ℚ) (558438259708,560792862709)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11243237042963,11249338242539), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11306402328747,11312831220022)⟩,⟨powerIntervalFromScaled (130379235127891837/250000000000000000:ℚ) (3858106131546,3863468446625), powerIntervalFromScaled (135764456426625427/250000000000000000:ℚ) (4093451322962,4098786794061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9736301629969,9737500738635), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9833478168284,9834239154390)⟩,⟨powerIntervalFromScaled (167344036768691837/250000000000000000:ℚ) (5558556272888,5563318627590), powerIntervalFromScaled (173437841751475427/250000000000000000:ℚ) (5857160389000,5861731257094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949)⟩,⟨powerIntervalFromScaled (27411129404716837/250000000000000000:ℚ) (394036471831,395899160436), powerIntervalFromScaled (34905720778550427/250000000000000000:ℚ) (561181281493,563543423283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11306402328747,11312831220022), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11369757697173,11376516915905)⟩,⟨powerIntervalFromScaled (527891706099283131/1000000000000000000:ℚ) (3927293647758,3932650188246), powerIntervalFromScaled (274816626588387539/500000000000000000:ℚ) (4166164614068,4171487747186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9833478168284,9834239154390), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743)⟩,⟨powerIntervalFromScaled (672394264215483131/1000000000000000000:ℚ) (5595260313452,5600000366382), powerIntervalFromScaled (348462834611537539/500000000000000000:ℚ) (5896408994955,5900953019305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (109937502881383131/1000000000000000000:ℚ) (395577806791,397445518801), powerIntervalFromScaled (70099978524187539/500000000000000000:ℚ) (564577740391,566949189685)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11369757697173,11376516915905), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11433303226933,11440395414962)⟩,⟨powerIntervalFromScaled (4275296747527779/8000000000000000:ℚ) (3998462916319,4003811662582), powerIntervalFromScaled (556353253591601523/1000000000000000000:ℚ) (4240893890713,4246202415925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029257654328,10029393305309)⟩,⟨powerIntervalFromScaled (5404098435250179/8000000000000000:ℚ) (5633259726263,5637976320661), powerIntervalFromScaled (700211497413201523/1000000000000000000:ℚ) (5937123826612,5941639602108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050)⟩,⟨powerIntervalFromScaled (882731444257379/8000000000000000:ℚ) (397705906308,399580539628), powerIntervalFromScaled (140887500040301523/1000000000000000000:ℚ) (568632838417,571015361003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11433303226933,11440395414962), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11497038996552,11504466801785)⟩,⟨powerIntervalFromScaled (541078400745626133/1000000000000000000:ℚ) (4071641652606,4076980458719), powerIntervalFromScaled (563218102285336883/1000000000000000000:ℚ) (4317666630999,4322958149664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029257654328,10029393305309), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10127538486358,10128132709135)⟩,⟨powerIntervalFromScaled (678711810010626133/1000000000000000000:ℚ) (5672336456021,5677028537227), powerIntervalFromScaled (703622659545836883/1000000000000000000:ℚ) (5979485353939,5983971306195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391)⟩,⟨powerIntervalFromScaled (110856573385026133/1000000000000000000:ℚ) (400425181361,402308634463), powerIntervalFromScaled (141685763815536883/1000000000000000000:ℚ) (573352467664,575747824954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11497038996552,11504466801785), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11560965084384,11568731160784)⟩,⟨powerIntervalFromScaled (547890923486278171/1000000000000000000:ℚ) (4146857911134,4152184501984), powerIntervalFromScaled (285114036031130951/500000000000000000:ℚ) (4396510631532,4401782613489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10127538486358,10128132709135), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10226334202623,10227393870732)⟩,⟨powerIntervalFromScaled (682024652491478171/1000000000000000000:ℚ) (5712887374025,5717553602488), powerIntervalFromScaled (353589061540830951/500000000000000000:ℚ) (6023740195168,6028194524199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620)⟩,⟨powerIntervalFromScaled (111483201602678171/1000000000000000000:ℚ) (403740845468,405635016162), powerIntervalFromScaled (71297498825030951/500000000000000000:ℚ) (578743206687,581153154243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11560965084384,11568731160784), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191)⟩,⟨powerIntervalFromScaled (554849954453170243/1000000000000000000:ℚ) (4224140077988,4229452046378), powerIntervalFromScaled (115476686649387779/200000000000000000:ℚ) (4477454000246,4482703781021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10226334202623,10227393870732), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901)⟩,⟨powerIntervalFromScaled (685451093182170243/1000000000000000000:ℚ) (5754924832785,5759563817977), powerIntervalFromScaled (142169304284607779/200000000000000000:ℚ) (6069508827225,6073929952971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (112221582750170243/1000000000000000000:ℚ) (407658911343,409565695513), powerIntervalFromScaled (28723089684047779/200000000000000000:ℚ) (584812315472,587238601499)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11689388527258,11697839132057)⟩,⟨powerIntervalFromScaled (112391156761320489/200000000000000000:ℚ) (4303516863362,4308811667125), powerIntervalFromScaled (584684453732164111/1000000000000000000:ℚ) (4560525149313,4565749927330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901), powerIntervalFromScaled (698613189/685265920:ℚ) (10425471768023,10427483060961)⟩,⟨powerIntervalFromScaled (137798278183240489/200000000000000000:ℚ) (5798461456564,5803071755221), powerIntervalFromScaled (714628093242264111/1000000000000000000:ℚ) (6116804059156,6121190345785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660)⟩,⟨powerIntervalFromScaled (22614396369260489/200000000000000000:ℚ) (412186185415,414107475717), powerIntervalFromScaled (144747360650164111/1000000000000000000:ℚ) (591567729038,594012092848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11689388527258,11697839132057), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11753886038167,11762682912256)⟩,⟨powerIntervalFromScaled (17787771847723953/31250000000000000:ℚ) (4385017294184,4390292253305), powerIntervalFromScaled (592131399025203023/1000000000000000000:ℚ) (4645752788153,4650949621958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10425471768023,10427483060961), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10525814353768,10528311882761)⟩,⟨powerIntervalFromScaled (5411295328723957/7812500000000000:ℚ) (5843510140186,5848090254549), powerIntervalFromScaled (718523074948703023/1000000000000000000:ℚ) (6165638957769,6169988711957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390)⟩,⟨powerIntervalFromScaled (3563583169180203/31250000000000000:ℚ) (417330260298,419267944816), powerIntervalFromScaled (145990976556703023/1000000000000000000:ℚ) (599018049747,601482220190)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11753886038167,11762682912256), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11818574179022,11827720000486)⟩,⟨powerIntervalFromScaled (288304492732632049/500000000000000000:ℚ) (4468670706864,4473923000607), powerIntervalFromScaled (599724532293287311/1000000000000000000:ℚ) (4733165916557,4738331722045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10525814353768,10528311882761), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10626673296994,10629664048693)⟩,⟨powerIntervalFromScaled (348207290322282049/500000000000000000:ℚ) (5890084047728,5894632423771), powerIntervalFromScaled (722531700733187311/1000000000000000000:ℚ) (6216026846132,6220338315340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859)⟩,⟨powerIntervalFromScaled (57554940763982049/500000000000000000:ℚ) (423099505315,425055466167), powerIntervalFromScaled (147346536095487311/1000000000000000000:ℚ) (607172538426,609658232277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11818574179022,11827720000486), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11883453027341,11892950480266)⟩,⟨powerIntervalFromScaled (116831385077776537/200000000000000000:ℚ) (4554506740139,4559733404187), powerIntervalFromScaled (151866028602023693/250000000000000000:ℚ) (4822793817923,4827925365583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10626673296994,10629664048693), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703)⟩,⟨powerIntervalFromScaled (140059595649036537/200000000000000000:ℚ) (5938196611076,5942711636737), powerIntervalFromScaled (181663550652723693/250000000000000000:ℚ) (6267981301960,6272252672708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (23259579972796537/200000000000000000:ℚ) (429503055219,431479167118), powerIntervalFromScaled (37203569250998693/250000000000000000:ℚ) (616041104349,618550024671)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11883453027341,11892950480266), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11948522660477,11958374434939)⟩,⟨powerIntervalFromScaled (29592639951493451/50000000000000000:ℚ) (4642555328047,4647753251643), powerIntervalFromScaled (615350403987563233/1000000000000000000:ℚ) (4914666052603,4919759964764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10829941714083,10833939983303)⟩,⟨powerIntervalFromScaled (35214812209673451/50000000000000000:ℚ) (5987861528379,5992341531778), powerIntervalFromScaled (730890810463063233/1000000000000000000:ℚ) (6321516155915,6325745552048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812)⟩,⟨powerIntervalFromScaled (5879948587128451/50000000000000000:ℚ) (436550797243,438548925994), powerIntervalFromScaled (150394434843063233/1000000000000000000:ℚ) (625634294208,628168128666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11948522660477,11958374434939), powerIntervalFromScaled (55951172033/51394944000:ℚ) (12013783155615,12023991947676)⟩,⟨powerIntervalFromScaled (299848442064487551/500000000000000000:ℚ) (4732846693014,4738012616123), powerIntervalFromScaled (12467673148758557/20000000000000000:ℚ) (5008812451373,5013865199469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10829941714083,10833939983303), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10932351913687,10936864533582)⟩,⟨powerIntervalFromScaled (354204812769187551/500000000000000000:ℚ) (6039092762390,6043536010051), powerIntervalFromScaled (14704835041546557/20000000000000000:ℚ) (6376645489801,6380830970754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220)⟩,⟨powerIntervalFromScaled (59506675087287551/500000000000000000:ℚ) (444253356623,446275357576), powerIntervalFromScaled (3041744860774557/20000000000000000:ℚ) (635963280152,638523699294)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (12013783155615,12023991947676), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12079234589781,12089803101472)⟩,⟨powerIntervalFromScaled (303844728040006269/500000000000000000:ℚ) (4825411339078,4830541849548), powerIntervalFromScaled (63156412899439241/100000000000000000:ℚ) (5105263109036,5110271010876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10932351913687,10936864533582), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11035279922273,11040313991218)⟩,⟨powerIntervalFromScaled (356319183552706269/500000000000000000:ℚ) (6091904538695,6096309233762), powerIntervalFromScaled (73970725318719241/100000000000000000:ℚ) (6433383634675,6437523193741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228)⟩,⟨powerIntervalFromScaled (60270642952206269/500000000000000000:ℚ) (452622080775,454669797211), powerIntervalFromScaled (15389293292169241/100000000000000000:ℚ) (647039846990,649628502486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12079234589781,12089803101472), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148)⟩,⟨powerIntervalFromScaled (615830787972053687/1000000000000000000:ℚ) (4920280045231,4925371575974), powerIntervalFromScaled (639892070759698481/1000000000000000000:ℚ) (5204048378134,5209007595184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11035279922273,11040313991218), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490)⟩,⟨powerIntervalFromScaled (716982711537853687/1000000000000000000:ℚ) (6146311343851,6150675624296), powerIntervalFromScaled (744287537510498481/1000000000000000000:ℚ) (6491745168884,6495836731473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (122183027451753687/1000000000000000000:ℚ) (461669022256,463744283719), powerIntervalFromScaled (155811733765898481/1000000000000000000:ℚ) (658876378664,661494901510)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12210710582480,12222006663353)⟩,⟨powerIntervalFromScaled (19503785957224429/31250000000000000:ℚ) (5017483858903,5022532685081), powerIntervalFromScaled (648367732742403027/1000000000000000000:ℚ) (5305198862795,5310105397475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11242690803326,11248789176284)⟩,⟨powerIntervalFromScaled (11272545302157527/15625000000000000:ℚ) (6202327923432,6206649860269), powerIntervalFromScaled (748982826786003027/1000000000000000000:ℚ) (6551744916005,6555786337902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17180728457675,17223829958139)⟩,⟨powerIntervalFromScaled (3873088161018179/31250000000000000:ℚ) (471406920709,473511541280), powerIntervalFromScaled (157843872826203027/1000000000000000000:ℚ) (671485844092,674135842772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12210710582480,12222006663353), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12276735294249,12288399236566)⟩,⟨powerIntervalFromScaled (316280406330105443/500000000000000000:ℚ) (5117054089574,5122056325796), powerIntervalFromScaled (656991362894756023/1000000000000000000:ℚ) (5408745412723,5413595105713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11242690803326,11248789176284), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11347174391007,11353815674114)⟩,⟨powerIntervalFromScaled (363009584452705443/500000000000000000:ℚ) (6259969279969,6264246875454), powerIntervalFromScaled (753793340810156023/1000000000000000000:ℚ) (6613397942728,6617387008358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17180728457675,17223829958139), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179)⟩,⟨powerIntervalFromScaled (62904455599455443/500000000000000000:ℚ) (481849183931,483984960435), powerIntervalFromScaled (159989575375256023/1000000000000000000:ℚ) (684881782477,687564841088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12276735294249,12288399236566), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12342951251522,12354985781093)⟩,⟨powerIntervalFromScaled (4007187752991757/6250000000000000:ℚ) (5219022302526,5223973900061), powerIntervalFromScaled (166440801786937057/250000000000000000:ℚ) (5514719117293,5519507644853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11347174391007,11353815674114), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11452177218120,11459368620121)⟩,⟨powerIntervalFromScaled (4566948478599257/6250000000000000:ℚ) (6319250670837,6323481856676), powerIntervalFromScaled (189679824367987057/250000000000000000:ℚ) (6676719556669,6680653977345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17443560722683,17488550789106)⟩,⟨powerIntervalFromScaled (49919351436477/390625000000000:ℚ) (493009868234,495178578396), powerIntervalFromScaled (40562266184737057/250000000000000000:ℚ) (699078288175,701795964512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12342951251522,12354985781093), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12409358530516,12421766379070)⟩,⟨powerIntervalFromScaled (324944549180167869/500000000000000000:ℚ) (5323420312729,5328317056731), powerIntervalFromScaled (337341754723353941/500000000000000000:ℚ) (5623151299796,5627874171098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11452177218120,11459368620121), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093)⟩,⟨powerIntervalFromScaled (367760448329017869/500000000000000000:ℚ) (6380187606030,6384370241579), powerIntervalFromScaled (381880456393453941/500000000000000000:ℚ) (6741725304100,6745602716287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17443560722683,17488550789106), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (64946473303517869/500000000000000000:ℚ) (504903658256,507107058798), powerIntervalFromScaled (82311281165303941/500000000000000000:ℚ) (714089995215,716843818824)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12409358530516,12421766379070), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12475957207290,12488741112465)⟩,⟨powerIntervalFromScaled (329389124235236737/500000000000000000:ℚ) (5430280178869,5435117685609), powerIntervalFromScaled (683752511785695251/1000000000000000000:ℚ) (5734073511814,5738726066288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11663742006982,11672055382470)⟩,⟨powerIntervalFromScaled (370223410734986737/500000000000000000:ℚ) (6442795845893,6446927716358), powerIntervalFromScaled (768918400930595251/1000000000000000000:ℚ) (6808430967650,6812248931215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17708537164771,17755449897413)⟩,⟨powerIntervalFromScaled (66053684987836737/500000000000000000:ℚ) (517545846369,519785671046), powerIntervalFromScaled (167110287685295251/1000000000000000000:ℚ) (729932061565,732723531759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12475957207290,12488741112465), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12542747357744,12555910063075)⟩,⟨powerIntervalFromScaled (66781775090210903/100000000000000000:ℚ) (5539634197513,5544407911631), powerIntervalFromScaled (34648522712034751/50000000000000000:ℚ) (5847517527720,5852094932413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11663742006982,11672055382470), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11770304673748,11779189958357)⟩,⟨powerIntervalFromScaled (74548976137390903/100000000000000000:ℚ) (6507091398762,6511170213397), powerIntervalFromScaled (38709598713574751/50000000000000000:ℚ) (6876852563928,6880608560400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17708537164771,17755449897413), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343)⟩,⟨powerIntervalFromScaled (13443704577530903/100000000000000000:ℚ) (530952311822,533230269411), powerIntervalFromScaled (8485622924629751/50000000000000000:ℚ) (746620153230,749450737069)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12542747357744,12555910063075), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12609729057621,12623273312533)⟩,⟨powerIntervalFromScaled (338503931855566809/500000000000000000:ℚ) (5651514897410,5656220089173), powerIntervalFromScaled (175584393750520249/250000000000000000:ℚ) (5963515339318,5968012586265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11770304673748,11779189958357), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11877387990001,11886852501535)⟩,⟨powerIntervalFromScaled (375324972405466809/500000000000000000:ℚ) (6573090518559,6577113908863), powerIntervalFromScaled (194895460850420249/250000000000000000:ℚ) (6947006341104,6950697771924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17975660179828,18024529869269)⟩,⟨powerIntervalFromScaled (68441104018766809/500000000000000000:ℚ) (545139499763,547457271992), powerIntervalFromScaled (43107322657045249/250000000000000000:ℚ) (764170428240,767041558483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12609729057621,12623273312533), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301)⟩,⟨powerIntervalFromScaled (686348842950507353/1000000000000000000:ℚ) (5765955033931,5770586796515), powerIntervalFromScaled (71185411040576589/100000000000000000:ℚ) (6082099150598,6086511054208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11877387990001,11886852501535), powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467)⟩,⟨powerIntervalFromScaled (755927598333907353/1000000000000000000:ℚ) (6640809702316,6644775220233), powerIntervalFromScaled (78508821716776589/100000000000000000:ℚ) (7018908776435,7022532961216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17975660179828,18024529869269), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (139443088866607353/1000000000000000000:ℚ) (560124400240,562483639675), powerIntervalFromScaled (17526099818506589/100000000000000000:ℚ) (782599520631,785512593654)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12744267407829,12758583033675)⟩,⟨powerIntervalFromScaled (34792047135196413/50000000000000000:ℚ) (5882987583655,5887540830428), powerIntervalFromScaled (28860811798604087/40000000000000000:ℚ) (6203301372649,6207622567106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12093117967349,12103762994313)⟩,⟨powerIntervalFromScaled (38066147332006413/50000000000000000:ℚ) (6710265687653,6714170803762), powerIntervalFromScaled (31628452108056087/40000000000000000:ℚ) (7092576573769,7096130748551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18244932149784,18295793275990)⟩,⟨powerIntervalFromScaled (7105995923621413/50000000000000000:ℚ) (575924527312,578326855193), powerIntervalFromScaled (7128311740176087/40000000000000000:ℚ) (801924524471,804880898160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12744267407829,12758583033675), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12811824208864,12826529667789)⟩,⟨powerIntervalFromScaled (705484415117796977/1000000000000000000:ℚ) (6002645739075,6007115200903), powerIntervalFromScaled (91417045174959561/125000000000000000:ℚ) (6327154618668,6331379555347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12093117967349,12103762994313), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12201765323578,12213011692937)⟩,⟨powerIntervalFromScaled (766836212602996977/1000000000000000000:ℚ) (6781475450204,6785317551922), powerIntervalFromScaled (99556413180959561/125000000000000000:ℚ) (7168026660990,7171507976493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18244932149784,18295793275990), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938)⟩,⟨powerIntervalFromScaled (144912925202896977/1000000000000000000:ℚ) (592557898352,595004902390), powerIntervalFromScaled (22658735900522061/125000000000000000:ℚ) (822162977982,825163969597)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12811824208864,12826529667789), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12879572860729,12894670925609)⟩,⟨powerIntervalFromScaled (715279510433843151/1000000000000000000:ℚ) (6124962903458,6129343126022), powerIntervalFromScaled (92662817583175773/125000000000000000:ℚ) (6453691699127,6457814644019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12201765323578,12213011692937), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12310934719581,12322789856918)⟩,⟨powerIntervalFromScaled (772467617302943151/1000000000000000000:ℚ) (6854456201004,6858232590774), powerIntervalFromScaled (100288553649250773/125000000000000000:ℚ) (7245276187438,7248681707323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18516355442789,18569242674197)⟩,⟨powerIntervalFromScaled (147822335575043151/1000000000000000000:ℚ) (610043013650,612536245775), powerIntervalFromScaled (23055936026100773/125000000000000000:ℚ) (843332847841,846379731859)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12879572860729,12894670925609), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12947513438391,12963006887937)⟩,⟨powerIntervalFromScaled (725226477019060299/1000000000000000000:ℚ) (6249972685824,6254258026952), powerIntervalFromScaled (150283812396568871/200000000000000000:ℚ) (6582945617043,6586960648200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12310934719581,12322789856918), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559)⟩,⟨powerIntervalFromScaled (778217380056860299/1000000000000000000:ℚ) (6929225383817,6932933277313), powerIntervalFromScaled (161656575219528871/200000000000000000:ℚ) (7324342521298,7327669220428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18516355442789,18569242674197), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (150848374305060299/1000000000000000000:ℚ) (628398836364,630939810451), powerIntervalFromScaled (37548160755368871/200000000000000000:ℚ) (865452513688,868546519618)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12947513438391,12963006887937), powerIntervalFromScaled (116129828791/102789888000:ℚ) (13015646016660,13031537635412)⟩,⟨powerIntervalFromScaled (735325561396842821/1000000000000000000:ℚ) (6377708896071,6381893523084), powerIntervalFromScaled (761686152864759311/1000000000000000000:ℚ) (6714949563387,6718850568380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12530841007935,12543936064897)⟩,⟨powerIntervalFromScaled (784085718448342821/1000000000000000000:ℚ) (7005800672461,7009437196779), powerIntervalFromScaled (814374846712759311/1000000000000000000:ℚ) (7405243246965,7408488009660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18789932413386,18844880605992)⟩,⟨powerIntervalFromScaled (153991264338842821/1000000000000000000:ℚ) (647644772923,650234962468), powerIntervalFromScaled (191150039528159311/1000000000000000000:ℚ) (888540752887,891683063073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (13015646016660,13031537635412), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13083970670196,13100263248512)⟩,⟨powerIntervalFromScaled (372788504137714663/500000000000000000:ℚ) (6508205540214,6512283427288), powerIntervalFromScaled (772104039143911909/1000000000000000000:ℚ) (6849736912613,6853517586004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12530841007935,12543936064897), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713)⟩,⟨powerIntervalFromScaled (395036424177664663/500000000000000000:ℚ) (7084199968068,7087762159926), powerIntervalFromScaled (820584540016411909/1000000000000000000:ℚ) (7487996162377,7491155780682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18789932413386,18844880605992), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467)⟩,⟨powerIntervalFromScaled (78625613439964663/500000000000000000:ℚ) (667800653896,670441489674), powerIntervalFromScaled (194675399471311909/1000000000000000000:ℚ) (912616725595,915808472994)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13083970670196,13100263248512), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13152487473506,13169183807550)⟩,⟨powerIntervalFromScaled (188995265144405643/250000000000000000:ℚ) (6641496815777,6645461741317), powerIntervalFromScaled (782672944998969037/1000000000000000000:ℚ) (6987341218305,6990995059136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12752839574626,12767204573539)⟩,⟨powerIntervalFromScaled (199044745994680643/250000000000000000:ℚ) (7164441396340,7167926200277), powerIntervalFromScaled (826912153435069037/1000000000000000000:ℚ) (7572619276346,7575690448291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467), powerIntervalFromScaled (4619292031/3426329600:ℚ) (19065665402680,19122709599142)⟩,⟨powerIntervalFromScaled (40157120354605643/250000000000000000:ℚ) (688886715409,691579583101), powerIntervalFromScaled (198317086028869037/1000000000000000000:ℚ) (937699960146,940942226097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13152487473506,13169183807550), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680)⟩,⟨powerIntervalFromScaled (9581724493349133/12500000000000000:ℚ) (6777617107283,6781462651315), powerIntervalFromScaled (396696546490257473/500000000000000000:ℚ) (7127796208942,7131316518235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12752839574626,12767204573539), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671)⟩,⟨powerIntervalFromScaled (10030054223360383/12500000000000000:ℚ) (7246543304764,7249947571342), powerIntervalFromScaled (416678941434257473/500000000000000000:ℚ) (7659130805847,7662110133718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (19065665402680,19122709599142), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (2051540571977883/12500000000000000:ℚ) (710923581124,713669818922), powerIntervalFromScaled (101037650031557473/500000000000000000:ℚ) (963810338803,967104150777)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13359191524880,13377115961028)⟩,⟨powerIntervalFromScaled (192574339166802027/250000000000000000:ℚ) (6826301217971,6830103093317), powerIntervalFromScaled (82217813011451169/100000000000000000:ℚ) (7509279873624,7512417377149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671), powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899)⟩,⟨powerIntervalFromScaled (199349911545027027/250000000000000000:ℚ) (7180516527039,7183985669603), powerIntervalFromScaled (85783534879311169/100000000000000000:ℚ) (7990471892397,7993086425965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601)⟩,⟨powerIntervalFromScaled (38413067602477027/250000000000000000:ℚ) (645560068055,648144967452), powerIntervalFromScaled (22386366697901169/100000000000000000:ℚ) (1119567031541,1123147750122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13359191524880,13377115961028), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13497956333843,13516713591585)⟩,⟨powerIntervalFromScaled (158427694546415051/200000000000000000:ℚ) (7111312557016,7114848747827), powerIntervalFromScaled (844719116049993769/1000000000000000000:ℚ) (7812370690907,7815183849307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344)⟩,⟨powerIntervalFromScaled (162068363871235051/200000000000000000:ℚ) (7351653600946,7354952784199), powerIntervalFromScaled (871661628629093769/1000000000000000000:ℚ) (8179584221766,8181981522940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (32224277645415051/200000000000000000:ℚ) (691981508492,694681932781), powerIntervalFromScaled (232307017515193769/1000000000000000000:ℚ) (1181878049329,1185564410217)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13497956333843,13516713591585), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13637491517297,13657092919846)⟩,⟨powerIntervalFromScaled (407297366122866191/500000000000000000:ℚ) (7408168558389,7411410334117), powerIntervalFromScaled (13560460239017527/15625000000000000:ℚ) (8127576612793,8130034296074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722)⟩,⟨powerIntervalFromScaled (411882028429066191/500000000000000000:ℚ) (7530480204176,7533595592191), powerIntervalFromScaled (27686385469694429/31250000000000000:ℚ) (8376679628882,8378843751409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846)⟩,⟨powerIntervalFromScaled (84531919722866191/500000000000000000:ℚ) (742449305236,745270165005), powerIntervalFromScaled (7538141202813179/31250000000000000:ℚ) (1248805826561,1252600316069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13637491517297,13657092919846), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (445815424135262769/500000000000000000:ℚ) (8455175476070,8457244842304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (450372479787462769/500000000000000000:ℚ) (8581914316755,8583828453909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (125302849863712769/500000000000000000:ℚ) (1320523125309,1324427670970)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T26Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T26Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T26Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T26Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T26Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T26Pack4Fast.wy smallRowParametersB6T26Pack4Fast.wz smallRowParametersB6T26Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T27Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9056744273129/8000000000000:ℚ),(2609648273129/8000000000000:ℚ),(-42139/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851)⟩,⟨powerIntervalFromScaled (79104735771987231/500000000000000000:ℚ) (673762407865,676418052237), powerIntervalFromScaled (193631624618559511/200000000000000000:ℚ) (9537618527131,9538277015366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (85843723/377904000:ℚ) (401078803644,407067509659)⟩,⟨powerIntervalFromScaled (20053940182087231/500000000000000000:ℚ) (90485043430,91108053160), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937)⟩,⟨powerIntervalFromScaled (14971160572337231/500000000000000000:ℚ) (59001366166,59444662662), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851), powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720)⟩,⟨powerIntervalFromScaled (108550706198292221/200000000000000000:ℚ) (4090096149681,4095432144886), powerIntervalFromScaled (207332948820815673/200000000000000000:ℚ) (10540104872172,10540914628148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (401078803644,407067509659), powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913)⟩,⟨powerIntervalFromScaled (104378883704672221/200000000000000000:ℚ) (3862192179791,3867554203791), powerIntervalFromScaled (183562400036975673/200000000000000000:ℚ) (8820842933361,8822457049550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937), powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734)⟩,⟨powerIntervalFromScaled (103904816388252221/200000000000000000:ℚ) (3836556940573,3841920686203), powerIntervalFromScaled (181507123242535673/200000000000000000:ℚ) (8676730758976,8678526980515)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720), powerIntervalFromScaled (20502227/535364000:ℚ) (8422471800,8701778954)⟩,⟨powerIntervalFromScaled (876204541621188151/1000000000000000000:ℚ) (8242025846413,8244350015283), powerIntervalFromScaled (202938489321911719/200000000000000000:ℚ) (10215356289868,10215674174734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913), powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282)⟩,⟨powerIntervalFromScaled (865260930012988151/1000000000000000000:ℚ) (8091863095903,8094361962903), powerIntervalFromScaled (198691675807851719/200000000000000000:ℚ) (9904443595631,9904582280604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734), powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958)⟩,⟨powerIntervalFromScaled (847459156845388151/1000000000000000000:ℚ) (7849471780522,7852244045745), powerIntervalFromScaled (198230655936891719/200000000000000000:ℚ) (9870841221200,9871028356304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8422471800,8701778954), powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128)⟩,⟨powerIntervalFromScaled (986436444605982913/1000000000000000000:ℚ) (9802194741141,9802480336923), powerIntervalFromScaled (1072877572459630903/1000000000000000000:ℚ) (11082266375973,11083929700398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282), powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485)⟩,⟨powerIntervalFromScaled (948502860670282913/1000000000000000000:ℚ) (9255681213722,9256725290891), powerIntervalFromScaled (1062118652291030903/1000000000000000000:ℚ) (10920294295614,10921698461976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958), powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560)⟩,⟨powerIntervalFromScaled (906535718662782913/1000000000000000000:ℚ) (8662748720890,8664562426031), powerIntervalFromScaled (1044562789221430903/1000000000000000000:ℚ) (10657618009773,10658609383852)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128), powerIntervalFromScaled (265308487/2141456000:ℚ) (107622013441,109893167872)⟩,⟨powerIntervalFromScaled (212048155514288469/200000000000000000:ℚ) (10892100702118,10893460115885), powerIntervalFromScaled (1080445427570470461/1000000000000000000:ℚ) (11196647707752,11198496133439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485), powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338)⟩,⟨powerIntervalFromScaled (203032798004968469/200000000000000000:ℚ) (10222291933990,10222620167609), powerIntervalFromScaled (1043005170948270461/1000000000000000000:ℚ) (10634410054562,10635365409586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907)⟩,⟨powerIntervalFromScaled (193160903453588469/200000000000000000:ℚ) (9503717243054,9504422745232), powerIntervalFromScaled (1001378515141770461/1000000000000000000:ℚ) (10020144150532,10020173599735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (265308487/2141456000:ℚ) (107622013441,109893167872), powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294)⟩,⟨powerIntervalFromScaled (1067216202289963691/1000000000000000000:ℚ) (10996942488187,10998468858099), powerIntervalFromScaled (13588766065186213/12500000000000000:ℚ) (11297550703630,11299563838448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338), powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723)⟩,⟨powerIntervalFromScaled (1015196762547063691/1000000000000000000:ℚ) (10222774020192,10223102973392), powerIntervalFromScaled (13031753527076213/12500000000000000:ℚ) (10627486471166,10628431095036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652)⟩,⟨powerIntervalFromScaled (957898998354163691/1000000000000000000:ℚ) (9390126456861,9390988198295), powerIntervalFromScaled (12419128398934963/12500000000000000:ℚ) (9905492188420,9905629358789)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294), powerIntervalFromScaled (739007411/4282912000:ℚ) (220848230677,224763003976)⟩,⟨powerIntervalFromScaled (214976738990066097/200000000000000000:ℚ) (11112551015040,11114263181196), powerIntervalFromScaled (1085168915925254623/1000000000000000000:ℚ) (11268226516863,11270191647892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723), powerIntervalFromScaled (10509804563/34263296000:ℚ) (769628495832,778777658904)⟩,⟨powerIntervalFromScaled (203896445891506097/200000000000000000:ℚ) (10285875290771,10286298718016), powerIntervalFromScaled (1033673455570054623/1000000000000000000:ℚ) (10495705641318,10496447275363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652), powerIntervalFromScaled (5159579209/12848736000:ℚ) (1380848128567,1393504504498)⟩,⟨powerIntervalFromScaled (191601908979626097/200000000000000000:ℚ) (9391711867705,9392571442189), powerIntervalFromScaled (976727671525154623/1000000000000000000:ℚ) (9661376290369,9661861667693)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (739007411/4282912000:ℚ) (220848230677,224763003976), powerIntervalFromScaled (80847089/428291200:ℚ) (268384705072,272896841957)⟩,⟨powerIntervalFromScaled (1075267034887983751/1000000000000000000:ℚ) (11118340921837,11120062439457), powerIntervalFromScaled (1085524461315194781/1000000000000000000:ℚ) (11273620201957,11275594154097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10509804563/34263296000:ℚ) (769628495832,778777658904), powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419)⟩,⟨powerIntervalFromScaled (1016549254441783751/1000000000000000000:ℚ) (10242675528792,10243034216821), powerIntervalFromScaled (1030646434799694781/1000000000000000000:ℚ) (10450836277247,10451509347138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5159579209/12848736000:ℚ) (1380848128567,1393504504498), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1504737453228,1517928217430)⟩,⟨powerIntervalFromScaled (950763897340683751/1000000000000000000:ℚ) (9287977319433,9288977854358), powerIntervalFromScaled (969524471526194781/1000000000000000000:ℚ) (9557316896119,9557947986217)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (268384705072,272896841957), powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956)⟩,⟨powerIntervalFromScaled (53439784910504423/50000000000000000:ℚ) (11020726527711,11022290976677), powerIntervalFromScaled (272119565103852149/250000000000000000:ℚ) (11318461310658,11320508744231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611)⟩,⟨powerIntervalFromScaled (50182906222229423/50000000000000000:ℚ) (10053483974149,10053562293692), powerIntervalFromScaled (257570152416527149/250000000000000000:ℚ) (10445417779657,10446082588673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1504737453228,1517928217430), powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008)⟩,⟨powerIntervalFromScaled (46441621815244423/50000000000000000:ℚ) (8976221577286,8977635511070), powerIntervalFromScaled (241210746399952149/250000000000000000:ℚ) (9489878358630,9490603001844)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956), powerIntervalFromScaled (306312941/1070728000:ℚ) (661568810167,669900281443)⟩,⟨powerIntervalFromScaled (1048066714092727943/1000000000000000000:ℚ) (10709883527136,10710956288444), powerIntervalFromScaled (33971210019797731/31250000000000000:ℚ) (11297208141759,11299220715159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1427380990389,1440243878648)⟩,⟨powerIntervalFromScaled (971032354372227943/1000000000000000000:ℚ) (9579070660759,9579671425208), powerIntervalFromScaled (31951474926535231/31250000000000000:ℚ) (10329604531851,10330093762059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008), powerIntervalFromScaled (1654578067/3212184000:ℚ) (2370251670189,2386028313077)⟩,⟨powerIntervalFromScaled (876453910929327943/1000000000000000000:ℚ) (8245457736837,8247777866215), powerIntervalFromScaled (14811842594897303/15625000000000000:ℚ) (9247902824179,9248957363824)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (661568810167,669900281443), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1020693679419767553/1000000000000000000:ℚ) (10303735456005,10304185726116), powerIntervalFromScaled (530766559491762769/500000000000000000:ℚ) (10911500886797,10912891083661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1427380990389,1440243878648), powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500)⟩,⟨powerIntervalFromScaled (933159970443567553/1000000000000000000:ℚ) (9037470403361,9038804346876), powerIntervalFromScaled (492475950480662769/500000000000000000:ℚ) (9780620816535,9780937211770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/3212184000:ℚ) (2370251670189,2386028313077), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (816576371144067553/1000000000000000000:ℚ) (7434548357977,7437763121968), powerIntervalFromScaled (445332416490662769/500000000000000000:ℚ) (8441777292667,8443862907921)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024)⟩,⟨powerIntervalFromScaled (122395576609/156250000000:ℚ) (6995946539454,6999592316603), powerIntervalFromScaled (216213084791571531/200000000000000000:ℚ) (11206034804151,11207898496942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783)⟩,⟨powerIntervalFromScaled (6700887640217/10000000000000:ℚ) (5567215681709,5571972806612), powerIntervalFromScaled (198781411761831531/200000000000000000:ℚ) (9910988384231,9911117613161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024)⟩,⟨powerIntervalFromScaled (553047037997/1250000000000:ℚ) (3033155508505,3038437034729), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (443235578200769097/1000000000000000000:ℚ) (3041161804617,3046445560438), powerIntervalFromScaled (1037354796289211849/1000000000000000000:ℚ) (10550355599085,10551181121708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589)⟩,⟨powerIntervalFromScaled (333991404276869097/1000000000000000000:ℚ) (2010214347744,2014923048837), powerIntervalFromScaled (924069647594311849/1000000000000000000:ℚ) (8908965030931,8910466099670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (695963377852911849/1000000000000000000:ℚ) (5884501999296,5889054207682)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912)⟩,⟨powerIntervalFromScaled (15186660777964327/200000000000000000:ℚ) (230204556470,231474140092), powerIntervalFromScaled (198874663369767779/200000000000000000:ℚ) (9917791032421,9917910426076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251)⟩,⟨powerIntervalFromScaled (648091091184327/200000000000000000:ℚ) (2280913729,2308978595), powerIntervalFromScaled (176948087654247779/200000000000000000:ℚ) (8359755947147,8361940359048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113164703386035673/200000000000000000:ℚ) (4346918061002,4352202574373)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912), powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373)⟩,⟨powerIntervalFromScaled (16557073755000489/200000000000000000:ℚ) (261219849341,262612073087), powerIntervalFromScaled (67207000288346589/100000000000000000:ℚ) (5591313230058,5596055698159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102)⟩,⟨powerIntervalFromScaled (8368148000420489/200000000000000000:ℚ) (96261120147,96915153357), powerIntervalFromScaled (59980930102776589/100000000000000000:ℚ) (4734144692202,4739310136857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (127585461871919511/200000000000000000:ℚ) (5180688595940,5185659574194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (305110901716312769/500000000000000000:ℚ) (4854857431023,4859976131170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (284780996492712769/500000000000000000:ℚ) (4388999572296,4394273504839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (52442189491787231/500000000000000000:ℚ) (369263334079,371044049058), powerIntervalFromScaled (43463186186858587/50000000000000000:ℚ) (8146686046965,8149121599897)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T27Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T27Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288138092262612769/500000000000000000:ℚ) (4464897967620,4470151333049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250), powerIntervalFromScaled (1753110803/2141456000:ℚ) (6477798830099,6490773503706)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2924113128201139/20000000000000000:ℚ) (600307148784,602774732491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204), powerIntervalFromScaled (19124323/30232320:ℚ) (3701848743277,3718840257388)⟩,⟨powerIntervalFromScaled (30003206515172221/200000000000000000:ℚ) (623332732035,625860608922), powerIntervalFromScaled (8415184772557139/20000000000000000:ℚ) (2818221800578,2823431677409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991)⟩,⟨powerIntervalFromScaled (18666893043112221/200000000000000000:ℚ) (311321888399,312901064319), powerIntervalFromScaled (7746753239339139/20000000000000000:ℚ) (2496838924662,2501896412266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1753110803/2141456000:ℚ) (6477798830099,6490773503706), powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45865073241815673/200000000000000000:ℚ) (1159751927467,1163401338611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3701848743277,3718840257388), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (26937060386074209/100000000000000000:ℚ) (1467653182117,1471766018199), powerIntervalFromScaled (101384074978255673/200000000000000000:ℚ) (3701159306761,3706527961579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991), powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237)⟩,⟨powerIntervalFromScaled (18496776126474209/100000000000000000:ℚ) (846815212698,849869570932), powerIntervalFromScaled (90043502748815673/200000000000000000:ℚ) (3111499861097,3116801892029)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7661064038267,7670476126487)⟩,⟨powerIntervalFromScaled (108314681792488151/1000000000000000000:ℚ) (387064475085,388904330370), powerIntervalFromScaled (26833421576634323/125000000000000000:ℚ) (1052927496541,1056389617500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692)⟩,⟨powerIntervalFromScaled (383723184471988151/1000000000000000000:ℚ) (2462826393751,2467864349147), powerIntervalFromScaled (61509518446071823/125000000000000000:ℚ) (3543681501758,3549046759584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353)⟩,⟨powerIntervalFromScaled (283749197305888151/1000000000000000000:ℚ) (1583666180547,1587927938358), powerIntervalFromScaled (50945133253996823/125000000000000000:ℚ) (2689839346536,2694995126959)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7661064038267,7670476126487), powerIntervalFromScaled (7670051947/8565824000:ℚ) (7868705184100,7877401517391)⟩,⟨powerIntervalFromScaled (150845143800909201/1000000000000000000:ℚ) (628379148608,630920071913), powerIntervalFromScaled (201895938432364319/1000000000000000000:ℚ) (962559066104,965850431673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5117666431385,5133489255555)⟩,⟨powerIntervalFromScaled (425236369984509201/1000000000000000000:ℚ) (2862200365094,2867426790993), powerIntervalFromScaled (477976638651964319/1000000000000000000:ℚ) (3396126300995,3401479119910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943)⟩,⟨powerIntervalFromScaled (317044439245709201/1000000000000000000:ℚ) (1862761453273,1867332205704), powerIntervalFromScaled (377825180886564319/1000000000000000000:ℚ) (2407643831095,2412648634702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7670051947/8565824000:ℚ) (7868705184100,7877401517391), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943)⟩,⟨powerIntervalFromScaled (78914304836449379/500000000000000000:ℚ) (671390854284,674040617152), powerIntervalFromScaled (41318638705511719/200000000000000000:ℚ) (995497301914,998852283189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5117666431385,5133489255555), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338)⟩,⟨powerIntervalFromScaled (215497040766699379/500000000000000000:ℚ) (2919073695322,2924320062933), powerIntervalFromScaled (96339413759811719/200000000000000000:ℚ) (3434868508630,3440225482531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943), powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482)⟩,⟨powerIntervalFromScaled (157147117109499379/500000000000000000:ℚ) (1839169646169,1843716780027), powerIntervalFromScaled (74657951568271719/200000000000000000:ℚ) (2365479869846,2370458101119)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8292984763795,8300141032302)⟩,⟨powerIntervalFromScaled (162126600388582913/1000000000000000000:ℚ) (698306477592,701022282805), powerIntervalFromScaled (208624362222879593/1000000000000000000:ℚ) (1009848526045,1013230723538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503)⟩,⟨powerIntervalFromScaled (433856831468482913/1000000000000000000:ℚ) (2947482760455,2952738481848), powerIntervalFromScaled (482541408774979593/1000000000000000000:ℚ) (3443680273913,3449038103626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482), powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467)⟩,⟨powerIntervalFromScaled (308357835672082913/1000000000000000000:ℚ) (1788571772724,1793066754098), powerIntervalFromScaled (365584612627079593/1000000000000000000:ℚ) (2294391342057,2299322278587)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8292984763795,8300141032302), powerIntervalFromScaled (15809824419/17131648000:ℚ) (8400933604130,8407681924021)⟩,⟨powerIntervalFromScaled (87298720788490517/500000000000000000:ℚ) (778268556771,781171830530), powerIntervalFromScaled (197931088402954017/1000000000000000000:ℚ) (935031099195,938268037040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5683526739424,5698344488876)⟩,⟨powerIntervalFromScaled (222765592545740517/500000000000000000:ℚ) (3064232232156,3069522240978), powerIntervalFromScaled (470450221000654017/1000000000000000000:ℚ) (3318177685546,3323520183905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795)⟩,⟨powerIntervalFromScaled (157761508499790517/500000000000000000:ℚ) (1849698628943,1854256357978), powerIntervalFromScaled (344648953603254017/1000000000000000000:ℚ) (2104745709555,2109534465241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (15809824419/17131648000:ℚ) (8400933604130,8407681924021), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240)⟩,⟨powerIntervalFromScaled (174507147982476577/1000000000000000000:ℚ) (777679808175,780581747112), powerIntervalFromScaled (24653590206477113/125000000000000000:ℚ) (930180982294,933408208860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5683526739424,5698344488876), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827)⟩,⟨powerIntervalFromScaled (444591663023776577/1000000000000000000:ℚ) (3054783538761,3060071017357), powerIntervalFromScaled (58621176015302113/125000000000000000:ℚ) (3302908961544,3308249127426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276)⟩,⟨powerIntervalFromScaled (310001054578876577/1000000000000000000:ℚ) (1802532724364,1807042301900), powerIntervalFromScaled (42329358744989613/125000000000000000:ℚ) (2051232362441,2055976579366)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8619091371232,8624995898395)⟩,⟨powerIntervalFromScaled (86882620129071109/500000000000000000:ℚ) (772847630582,775738589256), powerIntervalFromScaled (19587747308413707/100000000000000000:ℚ) (920872567605,924081052459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5918849744395,5933171648061)⟩,⟨powerIntervalFromScaled (221473832645771109/500000000000000000:ℚ) (3038272228969,3043555183650), powerIntervalFromScaled (46678654605103707/100000000000000000:ℚ) (3280442062123,3285778608592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7315089402129,7325636317230)⟩,⟨powerIntervalFromScaled (151850599187321109/500000000000000000:ℚ) (1749195721294,1753648673818), powerIntervalFromScaled (33184449559573707/100000000000000000:ℚ) (1991338496911,1996030445217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8619091371232,8624995898395), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8729301812083,8734770388425)⟩,⟨powerIntervalFromScaled (172376137724172819/1000000000000000000:ℚ) (763825833596,766696173438), powerIntervalFromScaled (19388224833276269/100000000000000000:ℚ) (907182263627,910362933984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5918849744395,5933171648061), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330)⟩,⟨powerIntervalFromScaled (440603491733672819/1000000000000000000:ℚ) (3014777821456,3020054113123), powerIntervalFromScaled (46390641101646269/100000000000000000:ℚ) (3250872914760,3256204355332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7315089402129,7325636317230), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789)⟩,⟨powerIntervalFromScaled (296627599687772819/1000000000000000000:ℚ) (1689915760478,1694302989118), powerIntervalFromScaled (32428244524306269/100000000000000000:ℚ) (1925303079215,1929934347911)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8729301812083,8734770388425), powerIntervalFromScaled (952094167/1007744000:ℚ) (8840267627709,8845290812820)⟩,⟨powerIntervalFromScaled (34068890577867291/200000000000000000:ℚ) (750691203844,753531246236), powerIntervalFromScaled (95624088090198639/500000000000000000:ℚ) (889208203497,892351896945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6159328225479,6173098976687)⟩,⟨powerIntervalFromScaled (87512727300527291/200000000000000000:ℚ) (2984397063762,2989664343151), powerIntervalFromScaled (230167001807198639/500000000000000000:ℚ) (3214314445265,3219639030307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789), powerIntervalFromScaled (267237269/302323200:ℚ) (7651444659610,7660889285479)⟩,⟨powerIntervalFromScaled (57756921124687291/200000000000000000:ℚ) (1624949231774,1629260940323), powerIntervalFromScaled (157976779809698639/500000000000000000:ℚ) (1853392285679,1857953710837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8840267627709,8845290812820), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649)⟩,⟨powerIntervalFromScaled (10479688161553011/62500000000000000:ℚ) (733543559531,736343541229), powerIntervalFromScaled (187980631793330903/1000000000000000000:ℚ) (867070393263,870167813105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6159328225479,6173098976687), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (27114550448528011/62500000000000000:ℚ) (2947243988566,2952499633012), powerIntervalFromScaled (456074572016330903/1000000000000000000:ℚ) (3170896673601,3176212328402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7651444659610,7660889285479), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783)⟩,⟨powerIntervalFromScaled (17511048635715511/62500000000000000:ℚ) (1554582167994,1558807794282), powerIntervalFromScaled (306862928603230903/1000000000000000000:ℚ) (1775900774161,1780382370333)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9064468371217,9068572241604)⟩,⟨powerIntervalFromScaled (32874574039648469/200000000000000000:ℚ) (712506016900,715256048327), powerIntervalFromScaled (4602131598319947/25000000000000000:ℚ) (840911040370,843952714066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6404978293515,6418141473858)⟩,⟨powerIntervalFromScaled (85883189394568469/200000000000000000:ℚ) (2903450041377,2908691093194), powerIntervalFromScaled (11278340978989947/25000000000000000:ℚ) (3120766881239,3126071145849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783), powerIntervalFromScaled (7726969997/8565824000:ℚ) (7995966606359,8004211779683)⟩,⟨powerIntervalFromScaled (54161783278068469/200000000000000000:ℚ) (1479131963431,1483260114709), powerIntervalFromScaled (7425397959764947/25000000000000000:ℚ) (1693153237497,1697544132961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9064468371217,9068572241604), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029)⟩,⟨powerIntervalFromScaled (80221675865468731/500000000000000000:ℚ) (687725484062,690415511121), powerIntervalFromScaled (179568027128970461/1000000000000000000:ℚ) (810895078341,813871319624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6404978293515,6418141473858), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477)⟩,⟨powerIntervalFromScaled (212159130393068731/500000000000000000:ℚ) (2853164284204,2858387390807), powerIntervalFromScaled (445517034899170461/1000000000000000000:ℚ) (3064089856398,3069379827410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (7995966606359,8004211779683), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8171298927978,8178907319193)⟩,⟨powerIntervalFromScaled (130343041207268731/500000000000000000:ℚ) (1398949486821,1402967880070), powerIntervalFromScaled (286418203614770461/1000000000000000000:ℚ) (1605506296463,1609794673075)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159)⟩,⟨powerIntervalFromScaled (144466021103463691/1000000000000000000:ℚ) (589886362401,592326237394), powerIntervalFromScaled (2251162601842463/12500000000000000:ℚ) (814365691775,817349580621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342)⟩,⟨powerIntervalFromScaled (405843795785163691/1000000000000000000:ℚ) (2673274725231,2678422883499), powerIntervalFromScaled (5561109030671213/12500000000000000:ℚ) (3057770041791,3063058324732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8171298927978,8178907319193), powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330)⟩,⟨powerIntervalFromScaled (231938318986363691/1000000000000000000:ℚ) (1179134862137,1182816675103), powerIntervalFromScaled (3509169922014963/12500000000000000:ℚ) (1559104119893,1563335415661)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111)⟩,⟨powerIntervalFromScaled (21998893747366097/200000000000000000:ℚ) (395877713436,397746401857), powerIntervalFromScaled (43667848273302149/250000000000000000:ℚ) (778750853813,781655220560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267)⟩,⟨powerIntervalFromScaled (73146329744246097/200000000000000000:ℚ) (2295741477394,2300673341794), powerIntervalFromScaled (109249563444627149/250000000000000000:ℚ) (2978757294981,2984022851852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525)⟩,⟨powerIntervalFromScaled (34076737579086097/200000000000000000:ℚ) (750944170652,753784799712), powerIntervalFromScaled (65626090479927149/250000000000000000:ℚ) (1413247573577,1417286019729)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (70191296765662769/500000000000000000:ℚ) (565654026283,568028418740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (198559659672012769/500000000000000000:ℚ) (2589621549434,2594728907734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (100519526247012769/500000000000000000:ℚ) (956588315304,959867974474)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (826861427627/5000000000000:ℚ) (718852715706,721617910789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (390421959949/1250000000000:ℚ) (1822443016273,1826973137210)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117)⟩,⟨powerIntervalFromScaled (36208264178171109/500000000000000000:ℚ) (214775522719,215981864819), powerIntervalFromScaled (164986445475930903/1000000000000000000:ℚ) (716400362003,719159707626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885)⟩,⟨powerIntervalFromScaled (27694724547269097/1000000000000000000:ℚ) (52636205418,53040507660), powerIntervalFromScaled (65513935194278891/500000000000000000:ℚ) (511370602273,513592692219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434)⟩,⟨powerIntervalFromScaled (109247252660371109/500000000000000000:ℚ) (1080502922049,1084014844456), powerIntervalFromScaled (354123105307630903/1000000000000000000:ℚ) (2189925729052,2194781303065)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595)⟩,⟨powerIntervalFromScaled (53244389970040517/500000000000000000:ℚ) (377556159852,379364578526), powerIntervalFromScaled (19802273603039613/125000000000000000:ℚ) (675063172164,677722037274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11891208465076,11900748061552)⟩,⟨powerIntervalFromScaled (3497888972497887/125000000000000000:ℚ) (53439991577,53849277613), powerIntervalFromScaled (42553394472459483/500000000000000000:ℚ) (272005235230,273438807917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15841449609825,15875225271853)⟩,⟨powerIntervalFromScaled (147218307632490517/500000000000000000:ℚ) (1671685958805,1676052370493), powerIntervalFromScaled (46183076156264613/125000000000000000:ℚ) (2330102825713,2335057916509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083)⟩,⟨powerIntervalFromScaled (111211477670782913/1000000000000000000:ℚ) (402302016174,404191540891), powerIntervalFromScaled (166084985058179593/1000000000000000000:ℚ) (723389516404,726165500654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11891208465076,11900748061552), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702)⟩,⟨powerIntervalFromScaled (13805026279920407/1000000000000000000:ℚ) (19008303879,19182779770), powerIntervalFromScaled (74118449873617087/1000000000000000000:ℚ) (222200008999,223436978753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15841449609825,15875225271853), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647)⟩,⟨powerIntervalFromScaled (320905664601282913/1000000000000000000:ℚ) (1896043924167,1900647256387), powerIntervalFromScaled (399592769114579593/1000000000000000000:ℚ) (2613252256767,2618371534560)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569)⟩,⟨powerIntervalFromScaled (126972762874191451/1000000000000000000:ℚ) (488384373261,490539479543), powerIntervalFromScaled (31464533618891719/200000000000000000:ℚ) (668244549276,670886490332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12414479311898,12426916016554)⟩,⟨powerIntervalFromScaled (3844937281408281/200000000000000000:ℚ) (30856713236,31117951462), powerIntervalFromScaled (51863114821408549/1000000000000000000:ℚ) (131790991164,132625652837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16602832458551,16641847860150)⟩,⟨powerIntervalFromScaled (358956308800791451/1000000000000000000:ℚ) (2233789920990,2238678005312), powerIntervalFromScaled (80453699590511719/200000000000000000:ℚ) (2638891841669,2644023699673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655)⟩,⟨powerIntervalFromScaled (64064158307249379/500000000000000000:ℚ) (494900464219,497074716439), powerIntervalFromScaled (3186019957635881/20000000000000000:ℚ) (680573770930,683246239918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12414479311898,12426916016554), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624)⟩,⟨powerIntervalFromScaled (276911406426119/20000000000000000:ℚ) (19090030114,19265135629), powerIntervalFromScaled (23687334821500621/500000000000000000:ℚ) (115444470579,116198044334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16602832458551,16641847860150), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785)⟩,⟨powerIntervalFromScaled (185730322511149379/500000000000000000:ℚ) (2348542198810,2353509448035), powerIntervalFromScaled (8316467739895881/20000000000000000:ℚ) (2769987773111,2775178347695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649)⟩,⟨powerIntervalFromScaled (128763955859308079/1000000000000000000:ℚ) (498496423608,500681187836), powerIntervalFromScaled (160762105623964319/1000000000000000000:ℚ) (689725262262,692420179449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12770057760273,12784522011732)⟩,⟨powerIntervalFromScaled (8925456567735681/1000000000000000000:ℚ) (10042647930,10144263137), powerIntervalFromScaled (43348781984891921/1000000000000000000:ℚ) (101378925949,102060021280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785), powerIntervalFromScaled (10987164879/8565824000:ℚ) (17121098633247,17163774266141)⟩,⟨powerIntervalFromScaled (383581386295908079/1000000000000000000:ℚ) (2461495073367,2466532250354), powerIntervalFromScaled (428999768873164319/1000000000000000000:ℚ) (2899334269611,2904573900694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472)⟩,⟨powerIntervalFromScaled (128876120246709201/1000000000000000000:ℚ) (499131818333,501318436048), powerIntervalFromScaled (161702066892408349/1000000000000000000:ℚ) (695633017897,698342332111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12770057760273,12784522011732), powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451)⟩,⟨powerIntervalFromScaled (4468179909691651/1000000000000000000:ℚ) (3649456364,3691828779), powerIntervalFromScaled (39788928432690799/1000000000000000000:ℚ) (89434281531,90051590449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (17121098633247,17163774266141), powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288)⟩,⟨powerIntervalFromScaled (395315158864709201/1000000000000000000:ℚ) (2572427964280,2577526452438), powerIntervalFromScaled (441793919274008349/1000000000000000000:ℚ) (3026701632203,3031981338710)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (57/128:ℚ) (1728235025894,1742272788979)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14674139838035,14700216484706)⟩,⟨powerIntervalFromScaled (135982534541627149/1000000000000000000:ℚ) (539905702793,542208850611), powerIntervalFromScaled (19347973521109323/125000000000000000:ℚ) (652526832182,655129372107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451), powerIntervalFromScaled (232463094817/205579776000:ℚ) (13040283521889,13056319532426)⟩,⟨powerIntervalFromScaled (1200738382390677/125000000000000000:ℚ) (11182228725,11293604244), powerIntervalFromScaled (29177300995372851/1000000000000000000:ℚ) (56809092847,57239078629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288), powerIntervalFromScaled (22207200821/17131648000:ℚ) (17515417889015,17560927507236)⟩,⟨powerIntervalFromScaled (414179872866927149/1000000000000000000:ℚ) (2753985638942,2759169540151), powerIntervalFromScaled (55106861302734323/125000000000000000:ℚ) (3017294693095,3022571711284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1728235025894,1742272788979), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14674139838035,14700216484706), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670)⟩,⟨powerIntervalFromScaled (27145689844050467/200000000000000000:ℚ) (538430472766,540729485085), powerIntervalFromScaled (77386803515979757/500000000000000000:ℚ) (652464041399,655066422819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232463094817/205579776000:ℚ) (13040283521889,13056319532426), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207)⟩,⟨powerIntervalFromScaled (3910462957170243/500000000000000000:ℚ) (8277796259,8363911009), powerIntervalFromScaled (5531436478869533/200000000000000000:ℚ) (52531852716,52935506615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22207200821/17131648000:ℚ) (17515417889015,17560927507236), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17647929655707,17694400979977)⟩,⟨powerIntervalFromScaled (83971250863650467/200000000000000000:ℚ) (2809377995534,2814584424042), powerIntervalFromScaled (223429381181329757/500000000000000000:ℚ) (3077599295454,3082892811226)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (59/128:ℚ) (1862529804506,1877010969521)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14820063059406,14847079159062)⟩,⟨powerIntervalFromScaled (135341801830586351/1000000000000000000:ℚ) (536188034293,538480749077), powerIntervalFromScaled (7731540475871559/50000000000000000:ℚ) (651583558591,654183716446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13222123282990,13239231669966)⟩,⟨powerIntervalFromScaled (307696969608441/50000000000000000:ℚ) (5829254763,5892910043), powerIntervalFromScaled (26255213902813649/1000000000000000000:ℚ) (48682280358,49061799024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17647929655707,17694400979977), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17780977929593,17828419521745)⟩,⟨powerIntervalFromScaled (425434315548786351/1000000000000000000:ℚ) (2864149740698,2869376877214), powerIntervalFromScaled (22638242289286559/50000000000000000:ℚ) (3137288840164,3142596987645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1862529804506,1877010969521), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14820063059406,14847079159062), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441)⟩,⟨powerIntervalFromScaled (33705545830800783/250000000000000000:ℚ) (533179072320,535463315351), powerIntervalFromScaled (77177476159881443/500000000000000000:ℚ) (649883701936,652479562062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13222123282990,13239231669966), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374)⟩,⟨powerIntervalFromScaled (2302689893468557/500000000000000000:ℚ) (3814555163,3858595494), powerIntervalFromScaled (6242948579599217/250000000000000000:ℚ) (45240597986,45598161188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17780977929593,17828419521745), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837)⟩,⟨powerIntervalFromScaled (107728417585475783/250000000000000000:ℚ) (2918276976964,2923523076456), powerIntervalFromScaled (229286360979681443/500000000000000000:ℚ) (3196338473769,3201659465917)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (61/128:ℚ) (2002258324016,2017153319148)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14966762006119,14994729301215)⟩,⟨powerIntervalFromScaled (33542297629649797/250000000000000000:ℚ) (529405385451,531678968519), powerIntervalFromScaled (76972799263495103/500000000000000000:ℚ) (647363818755,649953295923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13405316066282,13423516585613)⟩,⟨powerIntervalFromScaled (1587836516604897/500000000000000000:ℚ) (2214513194,2241857639), powerIntervalFromScaled (5951829150450203/250000000000000000:ℚ) (42187861001,42525628982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837), powerIntervalFromScaled (13510617343/10278988800:ℚ) (18048685192363,18098093100627)⟩,⟨powerIntervalFromScaled (109073484569374797/250000000000000000:ℚ) (2971736377134,2976999767884), powerIntervalFromScaled (232140989234095103/500000000000000000:ℚ) (3254723903642,3260056031332)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2002258324016,2017153319148), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14966762006119,14994729301215), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651)⟩,⟨powerIntervalFromScaled (133382425928854739/1000000000000000000:ℚ) (524869906470,527130625578), powerIntervalFromScaled (9587644839008731/62500000000000000:ℚ) (644024299680,646605295615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13405316066282,13423516585613), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368)⟩,⟨powerIntervalFromScaled (116577431510019/62500000000000000:ℚ) (1016683103,1030406081), powerIntervalFromScaled (22762168054845261/1000000000000000000:ℚ) (39506119944,39826231442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (18048685192363,18098093100627), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564)⟩,⟨powerIntervalFromScaled (441574744553254739/1000000000000000000:ℚ) (3024505169721,3029784252344), powerIntervalFromScaled (29368263063464981/62500000000000000:ℚ) (3312421384007,3317763015084)⟩⟩])

private theorem secondRLRRRRLChecked : secondRLRRRRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (63/128:ℚ) (2147451470659,2162728744285)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15114237244375,15143167521872)⟩,⟨powerIntervalFromScaled (26492299517164967/200000000000000000:ℚ) (519576725946,521822359512), powerIntervalFromScaled (152724684304717433/1000000000000000000:ℚ) (639866595103,642436996498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13589863251549,13609175766840)⟩,⟨powerIntervalFromScaled (674491198482567/1000000000000000000:ℚ) (229567154,233171271), powerIntervalFromScaled (4367346098455033/200000000000000000:ℚ) (37178596495,37483167548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18318542055490,18369950811184)⟩,⟨powerIntervalFromScaled (89351143962844967/200000000000000000:ℚ) (3076561125311,3081854371749), powerIntervalFromScaled (475403013235917433/1000000000000000000:ℚ) (3369407702851,3374757281151)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2147451470659,2162728744285), powerIntervalFromScaled (127/256:ℚ) (2184607145097,2199974830615)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15114237244375,15143167521872), powerIntervalFromScaled (83061503831/68526592000:ℚ) (15151227415639,15180400285651)⟩,⟨powerIntervalFromScaled (27128952552775413/200000000000000000:ℚ) (537944865409,540242515136), powerIntervalFromScaled (148184073670355229/1000000000000000000:ℚ) (612228226828,614727184388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13589863251549,13609175766840), powerIntervalFromScaled (158214885789/137053184000:ℚ) (13636211834168,13655805464711)⟩,⟨powerIntervalFromScaled (4275408423644771/1000000000000000000:ℚ) (3421432550,3461483143), powerIntervalFromScaled (3358527303744587/200000000000000000:ℚ) (25317141502,25538849239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18318542055490,18369950811184), powerIntervalFromScaled (27254105749/20557977600:ℚ) (18386342423708,18438256808855)⟩,⟨powerIntervalFromScaled (91215048775075413/200000000000000000:ℚ) (3170903507332,3176219163606), powerIntervalFromScaled (473969725990755229/1000000000000000000:ℚ) (3354556732126,3359904375739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/256:ℚ) (2184607145097,2199974830615), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (83061503831/68526592000:ℚ) (15151227415639,15180400285651), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (135105036005088151/1000000000000000000:ℚ) (534816326667,537105182469), powerIntervalFromScaled (147722272040256407/1000000000000000000:ℚ) (609438979482,611930626973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158214885789/137053184000:ℚ) (13636211834168,13655805464711), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (3793846171343593/1000000000000000000:ℚ) (2872653804,2907021550), powerIntervalFromScaled (16396522142011849/1000000000000000000:ℚ) (24448257756,24663612540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27254105749/20557977600:ℚ) (18386342423708,18438256808855), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (458616536811988151/1000000000000000000:ℚ) (3196785269317,3202106352550), powerIntervalFromScaled (476623988265656407/1000000000000000000:ℚ) (3382075168823,3387426321894)⟩⟩]))

private theorem secondRLRRRRRChecked : secondRLRRRRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split secondRLRRRRL secondRLRRRRR

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRRLChecked secondRLRRRRRChecked

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (129/256:ℚ) (2259950602936,2275492713555)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (83249392041/68526592000:ℚ) (15225353453779,15255013729965)⟩,⟨powerIntervalFromScaled (26906315420583241/200000000000000000:ℚ) (531498593103,533778093934), powerIntervalFromScaled (29445324443095673/200000000000000000:ℚ) (606449780034,608933572696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (28008223897/24185856000:ℚ) (13729163292679,13749322904943)⟩,⟨powerIntervalFromScaled (668492057344327/200000000000000000:ℚ) (2386715389,2415922308), powerIntervalFromScaled (3206104081056759/200000000000000000:ℚ) (23654014206,23863522124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (45578756957/34263296000:ℚ) (18522346800934,18575278966639)⟩,⟨powerIntervalFromScaled (92226538969083241/200000000000000000:ℚ) (3222476544798,3227802712761), powerIntervalFromScaled (95850629176575673/200000000000000000:ℚ) (3409403364889,3414757679961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (129/256:ℚ) (2259950602936,2275492713555), powerIntervalFromScaled (65/128:ℚ) (2298139301019,2313765365659)⟩ ![
    ⟨⟨powerIntervalFromScaled (83249392041/68526592000:ℚ) (15225353453779,15255013729965), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15262489338215,15292394429441)⟩,⟨powerIntervalFromScaled (133924338857900229/1000000000000000000:ℚ) (527992560429,530262142424), powerIntervalFromScaled (18337134175201277/125000000000000000:ℚ) (603261284239,605736674626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28008223897/24185856000:ℚ) (13729163292679,13749322904943), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13775766211233,13796210693301)⟩,⟨powerIntervalFromScaled (365162526548723/125000000000000000:ℚ) (1959890616,1984444472), powerIntervalFromScaled (15694677252099771/1000000000000000000:ℚ) (22932561634,23136724613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45578756957/34263296000:ℚ) (18522346800934,18575278966639), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18590550883405,18643995206068)⟩,⟨powerIntervalFromScaled (463623673573400229/1000000000000000000:ℚ) (3247974737173,3253305656246), powerIntervalFromScaled (60232143883038777/125000000000000000:ℚ) (3436538622457,3441895761091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2298139301019,2313765365659), powerIntervalFromScaled (131/256:ℚ) (2336673250096,2352381057210)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15262489338215,15292394429441), powerIntervalFromScaled (83437280251/68526592000:ℚ) (15299673811254,15329824459743)⟩,⟨powerIntervalFromScaled (13328327438098551/100000000000000000:ℚ) (524299202172,526558298544), powerIntervalFromScaled (146133575137688389/1000000000000000000:ℚ) (599874220913,602340658769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13775766211233,13796210693301), powerIntervalFromScaled (477634955131/411159552000:ℚ) (13822453951048,13843184557769)⟩,⟨powerIntervalFromScaled (2530415059711611/1000000000000000000:ℚ) (1588421394,1608814385), powerIntervalFromScaled (1538903831721449/100000000000000000:ℚ) (22282172754,22481488720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18590550883405,18643995206068), powerIntervalFromScaled (137202012997/102789888000:ℚ) (18658889610670,18712848271975)⟩,⟨powerIntervalFromScaled (46608942889998551/100000000000000000:ℚ) (3273277280834,3278612625934), powerIntervalFromScaled (484435956360888389/1000000000000000000:ℚ) (3463478274491,3468837907201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (131/256:ℚ) (2336673250096,2352381057210), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (83437280251/68526592000:ℚ) (15299673811254,15329824459743), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15336906881655,15367303830319)⟩,⟨powerIntervalFromScaled (4144010534073873/31250000000000000:ℚ) (520419570873,522667611802), powerIntervalFromScaled (9096004830739011/62500000000000000:ℚ) (596289392889,598746325028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477634955131/411159552000:ℚ) (13822453951048,13843184557769), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13869226533384,13890244521270)⟩,⟨powerIntervalFromScaled (135615850817239/62500000000000000:ℚ) (1268517250,1285224583), powerIntervalFromScaled (472301529069877/31250000000000000:ℚ) (21701250516,21896213607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137202012997/102789888000:ℚ) (18658889610670,18712848271975), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877)⟩,⟨powerIntervalFromScaled (14641559907248873/31250000000000000:ℚ) (3298381640855,3303721095369), powerIntervalFromScaled (30436844665476511/62500000000000000:ℚ) (3490219684472,3495581490654)⟩⟩]))

private theorem secondRRLLLLLChecked : secondRRLLLLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (133/256:ℚ) (2414778698597,2430643239357)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15336906881655,15367303830319), powerIntervalFromScaled (83625168461/68526592000:ℚ) (15374188558168,15404832550609)⟩,⟨powerIntervalFromScaled (131899480706450467/1000000000000000000:ℚ) (516354799335,518591211863), powerIntervalFromScaled (144904530056103589/1000000000000000000:ℚ) (592507678033,594954548219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13869226533384,13890244521270), powerIntervalFromScaled (159710034671/137053184000:ℚ) (13916083979474,13937390606698)⟩,⟨powerIntervalFromScaled (1839664334996411/1000000000000000000:ℚ) (996354441,1009832770), powerIntervalFromScaled (14868554120649533/1000000000000000000:ℚ) (21188336300,21379437129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877), powerIntervalFromScaled (137667755123/102789888000:ℚ) (18795971145935,18850965041239)⟩,⟨powerIntervalFromScaled (470945094474050467/1000000000000000000:ℚ) (3323285312679,3328628568391), powerIntervalFromScaled (489517779119103589/1000000000000000000:ℚ) (3516760246102,3522123913967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (133/256:ℚ) (2414778698597,2430643239357), powerIntervalFromScaled (67/128:ℚ) (2454351089635,2470290563616)⟩ ![
    ⟨⟨powerIntervalFromScaled (83625168461/68526592000:ℚ) (15374188558168,15404832550609), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15411518849537,15442410630044)⟩,⟨powerIntervalFromScaled (4098645601512103/31250000000000000:ℚ) (512106101955,514330309884), powerIntervalFromScaled (144238883942314907/1000000000000000000:ℚ) (588530030315,590966279145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159710034671/137053184000:ℚ) (13916083979474,13937390606698), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13963026310522,13984622836919)⟩,⟨powerIntervalFromScaled (1539895370185093/1000000000000000000:ℚ) (768075321,778761038), powerIntervalFromScaled (457931206906647/31250000000000000:ℚ) (20742117881,20929843844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137667755123/102789888000:ℚ) (18795971145935,18850965041239), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18864714026980,18920228823467)⟩,⟨powerIntervalFromScaled (7395858094141989/15625000000000000:ℚ) (3347985821826,3353332578848), powerIntervalFromScaled (492020703284614907/1000000000000000000:ℚ) (3543097383004,3548462609506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2454351089635,2470290563616), powerIntervalFromScaled (135/256:ℚ) (2494270514973,2510282594724)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15411518849537,15442410630044), powerIntervalFromScaled (83813056671/68526592000:ℚ) (15448897764494,15480038078046)⟩,⟨powerIntervalFromScaled (32594956757317311/250000000000000000:ℚ) (507674776126,509886199914), powerIntervalFromScaled (28707817955510137/200000000000000000:ℚ) (584357480947,586782545731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13963026310522,13984622836919), powerIntervalFromScaled (96125050579/82231910400:ℚ) (14010053547706,14031941234767)⟩,⟨powerIntervalFromScaled (254118910069863/200000000000000000:ℚ) (579788346,588095692), powerIntervalFromScaled (3617356718057689/250000000000000000:ℚ) (20361437055,20546272692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18864714026980,18920228823467), powerIntervalFromScaled (46044499083/34263296000:ℚ) (18933591698911,18989629589916)⟩,⟨powerIntervalFromScaled (118924836193392311/250000000000000000:ℚ) (3372480723600,3377830690297), powerIntervalFromScaled (98899648192910137/200000000000000000:ℚ) (3569228548450,3574595039215)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (135/256:ℚ) (2494270514973,2510282594724), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (83813056671/68526592000:ℚ) (15448897764494,15480038078046), powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028)⟩,⟨powerIntervalFromScaled (129568938652047921/1000000000000000000:ℚ) (503062203718,505260260384), powerIntervalFromScaled (142805098699809763/1000000000000000000:ℚ) (579991139572,582404454220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96125050579/82231910400:ℚ) (14010053547706,14031941234767), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047)⟩,⟨powerIntervalFromScaled (1031809398290237/1000000000000000000:ℚ) (427569427,433888403), powerIntervalFromScaled (14315483026752079/1000000000000000000:ℚ) (20045296790,20227724185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46044499083/34263296000:ℚ) (18933591698911,18989629589916), powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882)⟩,⟨powerIntervalFromScaled (478038332093747921/1000000000000000000:ℚ) (3396767602809,3402120495729), powerIntervalFromScaled (496950346285209763/1000000000000000000:ℚ) (3595151225076,3600518694334)⟩⟩]))

private theorem secondRRLLLLRChecked : secondRRLLLLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLLL : SmallRowFastTree := .split secondRRLLLLL secondRRLLLLR

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLLChecked secondRRLLLLRChecked

private def secondRRLLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (137/256:ℚ) (2575152221515,2591302416179)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028), powerIntervalFromScaled (84000944881/68526592000:ℚ) (15523801500070,15555441117395)⟩,⟨powerIntervalFromScaled (128723949006510349/1000000000000000000:ℚ) (498269852662,500453955682), powerIntervalFromScaled (5681474486147971/40000000000000000:ℚ) (575432195529,577833190434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047), powerIntervalFromScaled (482120401777/411159552000:ℚ) (14104362825052,14126836624535)⟩,⟨powerIntervalFromScaled (32943485292029/40000000000000000:ℚ) (307466148,312160215), powerIntervalFromScaled (14192010952589651/1000000000000000000:ℚ) (19792867783,19973367010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882), powerIntervalFromScaled (1108793915/822319104:ℚ) (19071751560952,19128842232607)⟩,⟨powerIntervalFromScaled (480351837642010349/1000000000000000000:ℚ) (3420844073500,3426199617298), powerIntervalFromScaled (19975078946995971/40000000000000000:ℚ) (3620862924623,3626231095131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (137/256:ℚ) (2575152221515,2591302416179), powerIntervalFromScaled (69/128:ℚ) (2616115372510,2632331019542)⟩ ![
    ⟨⟨powerIntervalFromScaled (84000944881/68526592000:ℚ) (15523801500070,15555441117395), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15561326338116,15593216727542)⟩,⟨powerIntervalFromScaled (63922406632134101/500000000000000000:ℚ) (493299278595,495468837816), powerIntervalFromScaled (28246866377234993/200000000000000000:ℚ) (570681919184,573070021110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (482120401777/411159552000:ℚ) (14104362825052,14126836624535), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14151644907430,14174413661978)⟩,⟨powerIntervalFromScaled (129194934045007/200000000000000000:ℚ) (215508000,218911568), powerIntervalFromScaled (7049527118765899/500000000000000000:ℚ) (19603494312,19782543916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1108793915/822319104:ℚ) (19071751560952,19128842232607), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19141033823695,19198654187280)⟩,⟨powerIntervalFromScaled (241319909676234101/500000000000000000:ℚ) (3444707778687,3450065706050), powerIntervalFromScaled (100355615571994993/200000000000000000:ℚ) (3646361187674,3651729790646)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2616115372510,2632331019542), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15561326338116,15593216727542), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15636521998229,15668916175718)⟩,⟨powerIntervalFromScaled (24445315183333021/200000000000000000:ℚ) (461909769798,463985760696), powerIntervalFromScaled (14418490312921981/100000000000000000:ℚ) (588207833383,590643220146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14151644907430,14174413661978), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14246464064930,14269826535568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3748313430386979/200000000000000000:ℚ) (29728911403,29982229445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19141033823695,19198654187280), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946)⟩,⟨powerIntervalFromScaled (96039464894913021/200000000000000000:ℚ) (3419234390681,3424589764977), powerIntervalFromScaled (51116224145201981/100000000000000000:ℚ) (3746556346451,3751924147334)⟩⟩])

private theorem secondRRLLLRLChecked : secondRRLLLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (71/128:ℚ) (2783459986991,2799912753797)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15636521998229,15668916175718), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15711912361619,15744813323549)⟩,⟨powerIntervalFromScaled (120218838489966107/1000000000000000000:ℚ) (450851878011,452894173971), powerIntervalFromScaled (28483565957191757/200000000000000000:ℚ) (577691547680,580098654662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14246464064930,14269826535568), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14341623352883,14365584625205)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18786954839933893/1000000000000000000:ℚ) (29834298584,30088359350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19419512597803,19479273807294)⟩,⟨powerIntervalFromScaled (484566958049166107/1000000000000000000:ℚ) (3464848567698,3470208319082), powerIntervalFromScaled (103172775632091757/200000000000000000:ℚ) (3797078061436,3802443969287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2783459986991,2799912753797), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15711912361619,15744813323549), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888)⟩,⟨powerIntervalFromScaled (59036816660728563/500000000000000000:ℚ) (439131000751,441137148185), powerIntervalFromScaled (140512825315811921/1000000000000000000:ℚ) (566421884756,568798375132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14341623352883,14365584625205), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9477633776071437/500000000000000000:ℚ) (30226137874,30482955381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19419512597803,19479273807294), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870)⟩,⟨powerIntervalFromScaled (244416828469928563/500000000000000000:ℚ) (3509572367409,3514935560018), powerIntervalFromScaled (520462725114011921/1000000000000000000:ℚ) (3846701924385,3852065018463)⟩⟩])

private theorem secondRRLLLRRChecked : secondRRLLLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split secondRRLLLRL secondRRLLLRR

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLLRLChecked secondRRLLLRRChecked

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (73/128:ℚ) (2956412108409,2973061160569)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15863277475627,15897201017450)⟩,⟨powerIntervalFromScaled (115790615750494439/1000000000000000000:ℚ) (426765014495,428732527390), powerIntervalFromScaled (138469516424059183/1000000000000000000:ℚ) (554412432342,556755935248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14532962990796,14558137175863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19246840110305561/1000000000000000000:ℚ) (30908747076,31170349241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19700152660496,19762090179360)⟩,⟨powerIntervalFromScaled (492997098397094439/1000000000000000000:ℚ) (3553388393553,3558754151384), powerIntervalFromScaled (524958432615059183/1000000000000000000:ℚ) (3895409493787,3900768918141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2956412108409,2973061160569), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15863277475627,15897201017450), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15939252364621,15973691712816)⟩,⟨powerIntervalFromScaled (28342361295619071/250000000000000000:ℚ) (413773523625,415699882754), powerIntervalFromScaled (136287534228425479/1000000000000000000:ℚ) (541678229730,543986338661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14532962990796,14558137175863), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4915500825155929/250000000000000000:ℚ) (31888979305,32157413675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19700152660496,19762090179360), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596)⟩,⟨powerIntervalFromScaled (124264240917344071/250000000000000000:ℚ) (3596279687460,3601647193108), powerIntervalFromScaled (529350655306425479/1000000000000000000:ℚ) (3943182760803,3948537723036)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15939252364621,15973691712816), powerIntervalFromScaled (42611109123/34263296000:ℚ) (16015422233644,16050380406425)⟩,⟨powerIntervalFromScaled (11080978498572307/100000000000000000:ℚ) (400177958281,402060610651), powerIntervalFromScaled (2679330282932787/20000000000000000:ℚ) (528235831991,530506103317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14725665158156,14752072755826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2020108397617693/100000000000000000:ℚ) (33176144348,33453483245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19982956310061,20047105785560)⟩,⟨powerIntervalFromScaled (50101293790122307/100000000000000000:ℚ) (3638229721650,3643598215035), powerIntervalFromScaled (10672781041202787/20000000000000000:ℚ) (3990004143018,3995353913028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (42611109123/34263296000:ℚ) (16015422233644,16050380406425), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583)⟩,⟨powerIntervalFromScaled (27027825598495279/250000000000000000:ℚ) (386001685215,387838043801), powerIntervalFromScaled (131506095789187499/1000000000000000000:ℚ) (514103381644,516333333255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14725665158156,14752072755826), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5216101288704721/250000000000000000:ℚ) (34781894473,35070239344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19982956310061,20047105785560), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387)⟩,⟨powerIntervalFromScaled (126216177508920279/250000000000000000:ℚ) (3679222393831,3684591170901), powerIntervalFromScaled (537823285869587499/1000000000000000000:ℚ) (4035856478548,4041200387264)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583), powerIntervalFromScaled (42798997333/34263296000:ℚ) (16168347187123,16204352085459)⟩,⟨powerIntervalFromScaled (105273668411796691/1000000000000000000:ℚ) (371270133843,373057577665), powerIntervalFromScaled (32226480713932789/250000000000000000:ℚ) (499300688785,501487798907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384), powerIntervalFromScaled (82471527879/68526592000:ℚ) (14919731185095,14947392799668)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21652286113703309/1000000000000000000:ℚ) (36720082208,37021567034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20267925832040,20334323094373)⟩,⟨powerIntervalFromScaled (508611972719896691/1000000000000000000:ℚ) (3719242021260,3724610432687), powerIntervalFromScaled (135475755936782789/250000000000000000:ℚ) (4080723020530,4086060458616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (42798997333/34263296000:ℚ) (16168347187123,16204352085459), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16245102408931,16281635219086)⟩,⟨powerIntervalFromScaled (51148278861499331/500000000000000000:ℚ) (356010940186,357746814795), powerIntervalFromScaled (126165643035856589/1000000000000000000:ℚ) (483849320933,485991027127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (14919731185095,14947392799668), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11282521239900669/500000000000000000:ℚ) (39006598423,39323392091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20267925832040,20334323094373), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980)⟩,⟨powerIntervalFromScaled (256127211107349331/500000000000000000:ℚ) (3758273335467,3763640785318), powerIntervalFromScaled (545877936625256589/1000000000000000000:ℚ) (4124587431925,4129917848481)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16245102408931,16281635219086), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059)⟩,⟨powerIntervalFromScaled (8822757518154209/100000000000000000:ℚ) (286720143970,288209125344), powerIntervalFromScaled (131052887582683147/1000000000000000000:ℚ) (511513446666,513735948075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871), powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3455505973965791/100000000000000000:ℚ) (72760666797,73284935809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759)⟩,⟨powerIntervalFromScaled (50483968488544209/100000000000000000:ℚ) (3678955593682,3684324371068), powerIntervalFromScaled (564301504852683147/1000000000000000000:ℚ) (4329822582694,4335111225159)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16554076526509,16592751437086)⟩,⟨powerIntervalFromScaled (16250569288587669/200000000000000000:ℚ) (254175815054,255540683108), powerIntervalFromScaled (2498167448829139/20000000000000000:ℚ) (476811692266,478932480490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7465597309212331/200000000000000000:ℚ) (81459071602,82032505693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905)⟩,⟨powerIntervalFromScaled (102255517475387669/200000000000000000:ℚ) (3747793238432,3753161004778), powerIntervalFromScaled (11436694362467139/20000000000000000:ℚ) (4414644735265,4419911930838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16554076526509,16592751437086), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16709736477493,16749500785622)⟩,⟨powerIntervalFromScaled (36856944717734777/500000000000000000:ℚ) (220427922678,221657615652), powerIntervalFromScaled (59098988905029763/500000000000000000:ℚ) (439807717429,441815964267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20303291299315223/500000000000000000:ℚ) (92135739752,92767669131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555)⟩,⟨powerIntervalFromScaled (258645129114834777/500000000000000000:ℚ) (3812447597050,3817812733938), powerIntervalFromScaled (289471820051679763/500000000000000000:ℚ) (4495165435957,4500410073006)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16709736477493,16749500785622), powerIntervalFromScaled (21822247139/17131648000:ℚ) (16866179080474,16907045075009)⟩,⟨powerIntervalFromScaled (65608276830585147/1000000000000000000:ℚ) (185889258070,186972733414), powerIntervalFromScaled (55459523716023427/500000000000000000:ℚ) (400755360437,402639882609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44393198990214853/1000000000000000000:ℚ) (104972140587,105672008728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959)⟩,⟨powerIntervalFromScaled (522875439888685147/1000000000000000000:ℚ) (3872817741360,3878178978930), powerIntervalFromScaled (292812898463523427/500000000000000000:ℚ) (4571270891234,4576492273002)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (21822247139/17131648000:ℚ) (16866179080474,16907045075009), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491)⟩,⟨powerIntervalFromScaled (56933630258882113/1000000000000000000:ℚ) (151060446462,151986896479), powerIntervalFromScaled (103068979264170927/1000000000000000000:ℚ) (359950497649,361699776224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48690138308117887/1000000000000000000:ℚ) (120164119433,120941433899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622)⟩,⟨powerIntervalFromScaled (528030922748882113/1000000000000000000:ℚ) (3928808951013,3934165345024), powerIntervalFromScaled (591878767877270927/1000000000000000000:ℚ) (4642853340080,4648051162240)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17340208196046,17384453410333)⟩,⟨powerIntervalFromScaled (11033500768812461/500000000000000000:ℚ) (37753552844,38061982168), powerIntervalFromScaled (110638483438737637/1000000000000000000:ℚ) (399273238291,401152958454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39560136700537539/500000000000000000:ℚ) (244475771473,245802499678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937)⟩,⟨powerIntervalFromScaled (253566963197312461/500000000000000000:ℚ) (3703440574934,3708809206135), powerIntervalFromScaled (628080926099137637/1000000000000000000:ℚ) (5064123759082,5069151117106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17340208196046,17384453410333), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (108175583852221/200000000000000000:ℚ) (166205426,168894319), powerIntervalFromScaled (737755701135421/8000000000000000:ℚ) (305895990880,307455527240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18319350302427779/200000000000000000:ℚ) (302878882114,304427436975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (102793248495112221/200000000000000000:ℚ) (3776661134922,3782027926557), powerIntervalFromScaled (5110916135138621/8000000000000000:ℚ) (5191827257966,5196792647224)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20868292078539511/200000000000000000:ℚ) (366470325692,368241649073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (164652402851798481/1000000000000000000:ℚ) (714279369736,717033646381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340)⟩,⟨powerIntervalFromScaled (460543347357301519/1000000000000000000:ℚ) (3216453167241,3221778169977), powerIntervalFromScaled (142221449804339511/200000000000000000:ℚ) (6072765955858,6077184699475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14187997789086589/100000000000000000:ℚ) (574502598505,576901074869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20545009793616589/100000000000000000:ℚ) (987449397605,990788984510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237)⟩,⟨powerIntervalFromScaled (45998592428283411/100000000000000000:ℚ) (3210759353310,3216083239448), powerIntervalFromScaled (22676049992413071/31250000000000000:ℚ) (6255106256961,6259387623362)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179120123358212769/500000000000000000:ℚ) (2227273875850,2232157210853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200788714085212769/500000000000000000:ℚ) (2632262231251,2637390871381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (152701627168787231/500000000000000000:ℚ) (1763555956508,1768024385121), powerIntervalFromScaled (43463186186858587/50000000000000000:ℚ) (8146686046965,8149121599897)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T27Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T27Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T27Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T27Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T27Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T27Pack4Fast.wy smallRowParametersB6T27Pack4Fast.wz smallRowParametersB6T27Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8665025273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323969273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-348683/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9265627273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5805275273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-495307/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9016436273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7504644273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-327571/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9056744273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2609648273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-42139/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T25Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T26Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB6T27Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
