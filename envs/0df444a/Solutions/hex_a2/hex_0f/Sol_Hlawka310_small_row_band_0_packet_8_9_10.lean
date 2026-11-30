-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_8_9_10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:39:24.178069+00:00
-- url     : https://prove2.me/submissions/63c960a4-67ad-427e-a11c-67a16247dff7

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

def smallRowParametersB0T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7909385273129/8000000000000:ℚ),(3346473273129/8000000000000:ℚ),(-953/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401)⟩,⟨powerIntervalFromScaled (16496272582137231/500000000000000000:ℚ) (64997932666,65500289980), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (44982853/535364000:ℚ) (53762496434,55110639230)⟩,⟨powerIntervalFromScaled (2688124821587231/500000000000000000:ℚ) (4464320278,4517282586), powerIntervalFromScaled (61917245495247577/100000000000000000:ℚ) (4928040945200,4933375272508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401), powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119)⟩,⟨powerIntervalFromScaled (508542609987933111/1000000000000000000:ℚ) (3685388085383,3691016577969), powerIntervalFromScaled (224998571340507311/250000000000000000:ℚ) (8559515002549,8561550652529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (464536888753133111/1000000000000000000:ℚ) (3224470445461,3230054710362), powerIntervalFromScaled (216615562236207311/250000000000000000:ℚ) (8092945573645,8095563953392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (53762496434,55110639230), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (485478845680233111/1000000000000000000:ℚ) (3441340150203,3446956960356), powerIntervalFromScaled (217993760261232311/250000000000000000:ℚ) (8169070635333,8171596680443)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119), powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759)⟩,⟨powerIntervalFromScaled (208456809966835241/250000000000000000:ℚ) (7647038190432,7650175121060), powerIntervalFromScaled (491297401029849861/500000000000000000:ℚ) (9744134141410,9744520273832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (188891124939985241/250000000000000000:ℚ) (6611585417686,6615769006869), powerIntervalFromScaled (469594561847899861/500000000000000000:ℚ) (9115454311923,9116745058038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (5106487/16730125:ℚ) (817625870506,827386430649)⟩,⟨powerIntervalFromScaled (195477090844585241/250000000000000000:ℚ) (6954688708382,6958551158813), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759), powerIntervalFromScaled (1433642201/6424368000:ℚ) (422248264158,428629215364)⟩,⟨powerIntervalFromScaled (941061342642432831/1000000000000000000:ℚ) (9142291085827,9143544537411), powerIntervalFromScaled (978892112654281887/1000000000000000000:ℚ) (9689979162701,9690445715359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872)⟩,⟨powerIntervalFromScaled (854986210191632831/1000000000000000000:ℚ) (7935214785420,7938020990398), powerIntervalFromScaled (901267759969781887/1000000000000000000:ℚ) (8577399977973,8579412503524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (817625870506,827386430649), powerIntervalFromScaled (144618763/428291200:ℚ) (1011822625962,1022867857944)⟩,⟨powerIntervalFromScaled (881637478384432831/1000000000000000000:ℚ) (8303050581652,8305411493259), powerIntervalFromScaled (927442830963281887/1000000000000000000:ℚ) (8947662618714,8949183792581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (422248264158,428629215364), powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061)⟩,⟨powerIntervalFromScaled (950935639089782227/1000000000000000000:ℚ) (9284251522868,9285305702423), powerIntervalFromScaled (494282642800080749/500000000000000000:ℚ) (9831662318221,9831917500843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (857394805610282227/1000000000000000000:ℚ) (7968236292490,7971003568668), powerIntervalFromScaled (451551828334030749/500000000000000000:ℚ) (8603204925188,8605183985847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (1011822625962,1022867857944), powerIntervalFromScaled (396278647/1070728000:ℚ) (1227886967009,1240152732747)⟩,⟨powerIntervalFromScaled (883918138821182227/1000000000000000000:ℚ) (8334776774051,8337098096962), powerIntervalFromScaled (464803924709880749/500000000000000000:ℚ) (8978513506992,8979992671230)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061), powerIntervalFromScaled (74016923/256974720:ℚ) (723468654619,732529827408)⟩,⟨powerIntervalFromScaled (956403457065667579/1000000000000000000:ℚ) (9363164019286,9364105991856), powerIntervalFromScaled (99387998952649719/100000000000000000:ℚ) (9909788772145,9909926065708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (855759346980667579/1000000000000000000:ℚ) (7945809561791,7948603299489), powerIntervalFromScaled (90091817348419719/100000000000000000:ℚ) (8572489104465,8574507985220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1227886967009,1240152732747), powerIntervalFromScaled (862020773/2141456000:ℚ) (1466040930599,1479442225101)⟩,⟨powerIntervalFromScaled (881712217296367579/1000000000000000000:ℚ) (8304089653494,8306449271450), powerIntervalFromScaled (92731680253159719/100000000000000000:ℚ) (8945867805201,8947391418070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (723468654619,732529827408), powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014)⟩,⟨powerIntervalFromScaled (239365242607840787/250000000000000000:ℚ) (9378451082312,9379371200291), powerIntervalFromScaled (248707726493687333/250000000000000000:ℚ) (9923788323410,9923904392774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (212522356097590787/250000000000000000:ℚ) (7868217090838,7871101633192), powerIntervalFromScaled (223680804482362333/250000000000000000:ℚ) (8485615124524,8487745717266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1466040930599,1479442225101), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (218755711035915787/250000000000000000:ℚ) (8211255723089,8213730133392), powerIntervalFromScaled (230143419594187333/250000000000000000:ℚ) (8850006270440,8851659349527)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1110613576244,1122241633210)⟩,⟨powerIntervalFromScaled (477054444441785161/500000000000000000:ℚ) (9330022180272,9331011401933), powerIntervalFromScaled (991418853403489007/1000000000000000000:ℚ) (9873585131850,9873777172314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023)⟩,⟨powerIntervalFromScaled (420198694951135161/500000000000000000:ℚ) (7736152563533,7739188964783), powerIntervalFromScaled (884534318242089007/1000000000000000000:ℚ) (8343355120529,8345665707476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (1000947731/2141456000:ℚ) (2009424692587,2024765406899)⟩,⟨powerIntervalFromScaled (431928255757335161/500000000000000000:ℚ) (8057043562166,8059705109857), powerIntervalFromScaled (909386880505789007/1000000000000000000:ℚ) (8691709464964,8693572853815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1110613576244,1122241633210), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436)⟩,⟨powerIntervalFromScaled (946352459870863607/1000000000000000000:ℚ) (9218272491247,9219419701854), powerIntervalFromScaled (983650786678069033/1000000000000000000:ℚ) (9759596647174,9759959733315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (826698737674763607/1000000000000000000:ℚ) (7550728135767,7553971929436), powerIntervalFromScaled (870371210305269033/1000000000000000000:ℚ) (8146899943993,8149452992925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (2009424692587,2024765406899), powerIntervalFromScaled (107041121/214145600:ℚ) (2315024281716,2331133446991)⟩,⟨powerIntervalFromScaled (848223355215363607/1000000000000000000:ℚ) (7842733846008,7845647956476), powerIntervalFromScaled (893769675043769033/1000000000000000000:ℚ) (8472268636037,8474416271148)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436), powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738)⟩,⟨powerIntervalFromScaled (907005005082633071/1000000000000000000:ℚ) (8658124344153,8660031790147), powerIntervalFromScaled (195993879657011027/200000000000000000:ℚ) (9705725336491,9706168553579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2315024281716,2331133446991), powerIntervalFromScaled (151167271/267682000:ℚ) (2994880204856,3012042318155)⟩,⟨powerIntervalFromScaled (792951224540933071/1000000000000000000:ℚ) (7100167669669,7103886072984), powerIntervalFromScaled (176434018936451027/200000000000000000:ℚ) (8310456295850,8312807982966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (471013551877462769/500000000000000000:ℚ) (9156144451879,9157378604627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2994880204856,3012042318155), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (414100989757312769/500000000000000000:ℚ) (7571004997443,7574226447560)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868)⟩,⟨powerIntervalFromScaled (1088012968283/2500000000000:ℚ) (2928489134897,2933992653262), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090)⟩,⟨powerIntervalFromScaled (278034611191/1000000000000:ℚ) (1511416068728,1515788499822), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (110947766281/500000000000:ℚ) (1083404735220,1087092148179), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174864716851739759/250000000000000000:ℚ) (5899828793089,5904590098792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135434134449464759/250000000000000000:ℚ) (4045950542852,4051551501418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (121341299127064759/250000000000000000:ℚ) (3440150986191,3445767676109)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (524841727376566889/1000000000000000000:ℚ) (3861077561146,3866699064498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (151408550855807311/250000000000000000:ℚ) (4769809761118,4775211056469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (218793289707682311/250000000000000000:ℚ) (8213338063679,8215809916599)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57155126363567577/100000000000000000:ℚ) (4378921745975,4384453500772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (8409119845908391/1000000000000000000:ℚ) (8640453044,8734136870), powerIntervalFromScaled (61875758403247577/100000000000000000:ℚ) (4923167357617,4928503864750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (429021187/267682000:ℚ) (26928062117636,27055383618656)⟩,⟨powerIntervalFromScaled (275712295780208391/1000000000000000000:ℚ) (1492817352815,1497164319405), powerIntervalFromScaled (96328170361197577/100000000000000000:ℚ) (9462737507493,9463536447045)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25206671811874,25317888655073)⟩,⟨powerIntervalFromScaled (192179183083644583/1000000000000000000:ℚ) (876221943814,879489534849), powerIntervalFromScaled (553300354552116861/1000000000000000000:ℚ) (4174086071619,4179665176524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399)⟩,⟨powerIntervalFromScaled (238973106996444583/1000000000000000000:ℚ) (1208717357322,1212628349807), powerIntervalFromScaled (577979836484716861/1000000000000000000:ℚ) (4451821855409,4457333188468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (26928062117636,27055383618656), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29268070502794,29418126881941)⟩,⟨powerIntervalFromScaled (580358456479644583/1000000000000000000:ℚ) (4478893683735,4484396966890), powerIntervalFromScaled (963324177238916861/1000000000000000000:ℚ) (9463353435267,9464151485070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25206671811874,25317888655073), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (132643590593587231/500000000000000000:ℚ) (1410247826453,1414477396178), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (144870618534037231/500000000000000000:ℚ) (1606292913510,1610789882073), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29268070502794,29418126881941), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (335713525139587231/500000000000000000:ℚ) (5554146443430,5559141903903), powerIntervalFromScaled (107670221706175469/100000000000000000:ℚ) (11150819750092,11152679705579)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (172850660409462769/500000000000000000:ℚ) (2084658240976,2089661487730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (221487453/428291200:ℚ) (2487236333611,2503692298880)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40820133252567577/100000000000000000:ℚ) (2664259493326,2669652356635)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4370543219915,4387721387976)⟩,⟨powerIntervalFromScaled (72580659302233111/1000000000000000000:ℚ) (208139580552,209375376364), powerIntervalFromScaled (182712220541465257/500000000000000000:ℚ) (2262590546472,2267736855857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604)⟩,⟨powerIntervalFromScaled (288315923839433111/1000000000000000000:ℚ) (1594642059959,1599124207925), powerIntervalFromScaled (281352261457265257/500000000000000000:ℚ) (4279236739403,4284793410484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2487236333611,2503692298880), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3450760833391,3468205615308)⟩,⟨powerIntervalFromScaled (164532236569033111/1000000000000000000:ℚ) (696686174888,699529410327), powerIntervalFromScaled (230328992866165257/500000000000000000:ℚ) (3184803937737,3190379879899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4370543219915,4387721387976), powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879)⟩,⟨powerIntervalFromScaled (81947674799560337/500000000000000000:ℚ) (692708857633,695541949279), powerIntervalFromScaled (107352413782607311/250000000000000000:ℚ) (2871103544018,2876586248920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (196575494804560337/500000000000000000:ℚ) (2520533117369,2525849193558), powerIntervalFromScaled (161253747040757311/250000000000000000:ℚ) (5234663412106,5239846080373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3450760833391,3468205615308), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (123794850325660337/500000000000000000:ℚ) (1273602200663,1277620999556), powerIntervalFromScaled (130346973445707311/250000000000000000:ℚ) (3823628391658,3829252429002)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903)⟩,⟨powerIntervalFromScaled (66086157113235241/250000000000000000:ℚ) (1402857570854,1407076278506), powerIntervalFromScaled (388665197179469547/1000000000000000000:ℚ) (2478195070677,2483486168044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (124653495960310241/250000000000000000:ℚ) (3579668135728,3585294700674), powerIntervalFromScaled (618072584420169547/1000000000000000000:ℚ) (4915123909248,4920463997874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5209862463879,5225986867907)⟩,⟨powerIntervalFromScaled (85512079913135241/250000000000000000:ℚ) (2052222040566,2057196759321), powerIntervalFromScaled (472481852803469547/1000000000000000000:ℚ) (3306209991101,3311809063447)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6284206913775,6298057699006)⟩,⟨powerIntervalFromScaled (5983265647390403/20000000000000000:ℚ) (1683995041662,1688587588182), powerIntervalFromScaled (45036103708845701/125000000000000000:ℚ) (2215808018799,2220918859885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190)⟩,⟨powerIntervalFromScaled (10709912335022403/20000000000000000:ℚ) (3977334092196,3982944215297), powerIntervalFromScaled (74356094826945701/125000000000000000:ℚ) (4644950730943,4650399220285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5209862463879,5225986867907), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5540153691675,5555681615492)⟩,⟨powerIntervalFromScaled (7468017814418403/20000000000000000:ℚ) (2335873531585,2341072437059), powerIntervalFromScaled (54768491911558201/125000000000000000:ℚ) (2957767230663,2963280703348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6284206913775,6298057699006), powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867)⟩,⟨powerIntervalFromScaled (148778783866598771/500000000000000000:ℚ) (1670669422277,1675245974617), powerIntervalFromScaled (178453388214599861/500000000000000000:ℚ) (2185172105598,2190258903078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (267827212479448771/500000000000000000:ℚ) (3979075426514,3984685339287), powerIntervalFromScaled (296798909563649861/500000000000000000:ℚ) (4630538352206,4635991961491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5540153691675,5555681615492), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5881141561811,5895955976345)⟩,⟨powerIntervalFromScaled (184006698442698771/500000000000000000:ℚ) (2286293719387,2291457432570), powerIntervalFromScaled (215656049319599861/500000000000000000:ℚ) (2889900552591,2895390266571)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6741922621036,6754531246148)⟩,⟨powerIntervalFromScaled (308471139564032831/1000000000000000000:ℚ) (1761908559476,1766591432015), powerIntervalFromScaled (338807565066376111/1000000000000000000:ℚ) (2023584020345,2028532899958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862)⟩,⟨powerIntervalFromScaled (547337768892632831/1000000000000000000:ℚ) (4107855329347,4113446492562), powerIntervalFromScaled (577330139783376111/1000000000000000000:ℚ) (4444436661923,4449950147379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5881141561811,5895955976345), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6055657196265,6070069914469)⟩,⟨powerIntervalFromScaled (376917272731932831/1000000000000000000:ℚ) (2368418474291,2373639603081), powerIntervalFromScaled (409440363861076111/1000000000000000000:ℚ) (2676205984827,2681604687749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6741922621036,6754531246148), powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732)⟩,⟨powerIntervalFromScaled (305174881441962981/1000000000000000000:ℚ) (1734186594621,1738837945516), powerIntervalFromScaled (335013155910281887/1000000000000000000:ℚ) (1990218889884,1995136882416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (544735995614062981/1000000000000000000:ℚ) (4079062830754,4084658728578), powerIntervalFromScaled (574338523712981887/1000000000000000000:ℚ) (4410481632351,4416004772075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6055657196265,6070069914469), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6232859437541,6246839944657)⟩,⟨powerIntervalFromScaled (371531895549462981/1000000000000000000:ℚ) (2318634763639,2323821617186), powerIntervalFromScaled (403639698387381887/1000000000000000000:ℚ) (2620426047445,2625796779669)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7056483646657,7068152810571)⟩,⟨powerIntervalFromScaled (301118131038782227/1000000000000000000:ℚ) (1700264101115,1704875956012), powerIntervalFromScaled (82614245664778617/250000000000000000:ℚ) (1950392615964,1955272618236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4649445746474,4666351849197)⟩,⟨powerIntervalFromScaled (541298227176182227/1000000000000000000:ℚ) (4041119141082,4046720803509), powerIntervalFromScaled (142627375481103617/250000000000000000:ℚ) (4367144758537,4372679639225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6232859437541,6246839944657), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6412752328446,6426269700196)⟩,⟨powerIntervalFromScaled (365306442076282227/1000000000000000000:ℚ) (2261512107102,2266657615648), powerIntervalFromScaled (99249257283053617/250000000000000000:ℚ) (2557016730170,2562353457814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7056483646657,7068152810571), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026)⟩,⟨powerIntervalFromScaled (296303235001120401/1000000000000000000:ℚ) (1660283663102,1664847637105), powerIntervalFromScaled (162570873675130749/500000000000000000:ℚ) (1904260762655,1909095202318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4649445746474,4666351849197), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (537026598567820401/1000000000000000000:ℚ) (3994131565781,3999739611463), powerIntervalFromScaled (282922768684280749/500000000000000000:ℚ) (4314544851392,4320093098924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6412752328446,6426269700196), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6595339863224,6608362770242)⟩,⟨powerIntervalFromScaled (358243100479520401/1000000000000000000:ℚ) (2197260587769,2202356950490), powerIntervalFromScaled (194757439585680749/500000000000000000:ℚ) (2486196812948,2491492715453)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649)⟩,⟨powerIntervalFromScaled (274398015341567579/1000000000000000000:ℚ) (1482324649752,1486657093977), powerIntervalFromScaled (32844589065099719/100000000000000000:ℚ) (1932896122013,1937759042411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (515979942533267579/1000000000000000000:ℚ) (3765228223610,3770855091518), powerIntervalFromScaled (56972483597409719/100000000000000000:ℚ) (4358280964911,4363818166251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6595339863224,6608362770242), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6968614605866,6980552996502)⟩,⟨powerIntervalFromScaled (331601140156267579/1000000000000000000:ℚ) (1960369455246,1965259090263), powerIntervalFromScaled (39057151291009719/100000000000000000:ℚ) (2496159089756,2501460919681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463)⟩,⟨powerIntervalFromScaled (65156410546615787/250000000000000000:ℚ) (1373820736652,1377996186253), powerIntervalFromScaled (78232046116487333/250000000000000000:ℚ) (1799617644457,1804342324924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (125690207059990787/250000000000000000:ℚ) (3623702967099,3629330907048), powerIntervalFromScaled (138782043991162333/250000000000000000:ℚ) (4194457330724,4200032402520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6968614605866,6980552996502), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7352714693529,7363438495506)⟩,⟨powerIntervalFromScaled (78192803220540787/250000000000000000:ℚ) (1798285206106,1803008430065), powerIntervalFromScaled (92579077712512333/250000000000000000:ℚ) (2307444889004,2312623814652)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463), powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696)⟩,⟨powerIntervalFromScaled (104564689667485161/500000000000000000:ℚ) (992666045391,996177830539), powerIntervalFromScaled (307114475125669033/1000000000000000000:ℚ) (1750481662596,1755151623503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144)⟩,⟨powerIntervalFromScaled (225724483195085161/500000000000000000:ℚ) (3091267570014,3096820878251), powerIntervalFromScaled (549928336552769033/1000000000000000000:ℚ) (4136588648347,4142174779151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7352714693529,7363438495506), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8153511532363,8161403635964)⟩,⟨powerIntervalFromScaled (125096344304085161/500000000000000000:ℚ) (1293417450650,1297468151407), powerIntervalFromScaled (359440674949569033/1000000000000000000:ℚ) (2208112193063,2213217055634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389)⟩,⟨powerIntervalFromScaled (165224588817533071/1000000000000000000:ℚ) (701018193188,703872437464), powerIntervalFromScaled (51419512158171027/200000000000000000:ℚ) (1346456171340,1350589994408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (406489251071833071/1000000000000000000:ℚ) (2647780347571,2653165021102), powerIntervalFromScaled (100042149666671027/200000000000000000:ℚ) (3596603416686,3602230607895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8153511532363,8161403635964), powerIntervalFromScaled (814772927/856582400:ℚ) (8997965115348,9002468919379)⟩,⟨powerIntervalFromScaled (193908564418533071/1000000000000000000:ℚ) (887886521129,891179593539), powerIntervalFromScaled (59664273923511027/200000000000000000:ℚ) (1677003857150,1681588032653)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (99542589219912769/500000000000000000:ℚ) (923098281399,926466862402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8997965115348,9002468919379), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (113946744232712769/500000000000000000:ℚ) (1126911917693,1130679347742)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2978909721893/10000000000000:ℚ) (1673433492965,1678013376233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (2594629349/2141456000:ℚ) (14964732520874,14993486066049)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3716586066049/10000000000000:ℚ) (2319802187080,2324989862967)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617)⟩,⟨powerIntervalFromScaled (151731600333632831/1000000000000000000:ℚ) (618176152479,620812448521), powerIntervalFromScaled (106999258374587333/250000000000000000:ℚ) (2857171821752,2862649210381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59935418356662333/250000000000000000:ℚ) (1214460264321,1218381009742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (14964732520874,14993486066049), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17305261419274,17350514037976)⟩,⟨powerIntervalFromScaled (225017516266232831/1000000000000000000:ℚ) (1105981622959,1109710886029), powerIntervalFromScaled (136712293808562333/250000000000000000:ℚ) (4102443331466,4108035408232)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617), powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970)⟩,⟨powerIntervalFromScaled (5722304817754403/20000000000000000:ℚ) (1576706975681,1581166054100), powerIntervalFromScaled (223091882001849861/500000000000000000:ℚ) (3038194370670,3043732919842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665)⟩,⟨powerIntervalFromScaled (1982483231840403/20000000000000000:ℚ) (329738591101,331463129954), powerIntervalFromScaled (135301444586599861/500000000000000000:ℚ) (1452160228770,1456450287952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17305261419274,17350514037976), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18542456594847,18597058536624)⟩,⟨powerIntervalFromScaled (8082303883950403/20000000000000000:ℚ) (2624984200433,2630357285956), powerIntervalFromScaled (294826660734549861/500000000000000000:ℚ) (4585187565734,4590656837453)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114)⟩,⟨powerIntervalFromScaled (177227847542168441/500000000000000000:ℚ) (2163055452230,2168124484232), powerIntervalFromScaled (442666220980269547/1000000000000000000:ℚ) (3002903162865,3008431114610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169)⟩,⟨powerIntervalFromScaled (90054968436118441/500000000000000000:ℚ) (796217657318,799303890956), powerIntervalFromScaled (273927515885769547/1000000000000000000:ℚ) (1478574172824,1482901398680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18542456594847,18597058536624), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19177851974124,19237411222773)⟩,⟨powerIntervalFromScaled (248426395448318441/500000000000000000:ℚ) (3561018857469,3566644591027), powerIntervalFromScaled (598966186446169547/1000000000000000000:ℚ) (4692490518335,4697921635983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185)⟩,⟨powerIntervalFromScaled (19445485945971799/50000000000000000:ℚ) (2480496961672,2485789445395), powerIntervalFromScaled (437681686864869039/1000000000000000000:ℚ) (2953122153495,2958634076586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16243927939980,16281497428837)⟩,⟨powerIntervalFromScaled (11069212510936799/50000000000000000:ℚ) (1079721690895,1083402208729), powerIntervalFromScaled (272490723230069039/1000000000000000000:ℚ) (1467140105351,1471451331938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19177851974124,19237411222773), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19499757026263,19561866528286)⟩,⟨powerIntervalFromScaled (27200900878091799/50000000000000000:ℚ) (4071128842612,4076725990589), powerIntervalFromScaled (600527633174969039/1000000000000000000:ℚ) (4710559764142,4715984085583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (99412584197135241/250000000000000000:ℚ) (2563230805887,2568570971314), powerIntervalFromScaled (447448710280923807/1000000000000000000:ℚ) (3050917946450,3056460162188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16243927939980,16281497428837), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (58414950110310241/250000000000000000:ℚ) (1169256294174,1173099130879), powerIntervalFromScaled (285890084512923807/1000000000000000000:ℚ) (1574875693576,1579332398939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19499757026263,19561866528286), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (139810677267385241/250000000000000000:ℚ) (4240431111356,4245996526619), powerIntervalFromScaled (616927953738523807/1000000000000000000:ℚ) (4901692821951,4907038846162)⟩⟩])))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377)⟩,⟨powerIntervalFromScaled (405992593182206603/1000000000000000000:ℚ) (2643006085659,2648388357219), powerIntervalFromScaled (114204693364907311/250000000000000000:ℚ) (3145699619315,3151266617237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16837108285439,16878932224254)⟩,⟨powerIntervalFromScaled (245620322962706603/1000000000000000000:ℚ) (1258676036314,1262670493251), powerIntervalFromScaled (74744299886832311/250000000000000000:ℚ) (1682449015381,1687039714572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20151992980000,20219347510152)⟩,⟨powerIntervalFromScaled (574154804933506603/1000000000000000000:ℚ) (4408399151862,4413922870715), powerIntervalFromScaled (158254682034282311/250000000000000000:ℚ) (5091585202809,5096842155756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377), powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496)⟩,⟨powerIntervalFromScaled (103483698167907519/250000000000000000:ℚ) (2719684750534,2725104020513), powerIntervalFromScaled (232894970818553949/500000000000000000:ℚ) (3237318243334,3242905043506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16837108285439,16878932224254), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464)⟩,⟨powerIntervalFromScaled (64316056898482519/250000000000000000:ℚ) (1347744874190,1351880676584), powerIntervalFromScaled (155875125016953949/500000000000000000:ℚ) (1789626634025,1794340356307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20151992980000,20219347510152), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20482328284256,20552378112755)⟩,⟨powerIntervalFromScaled (147188174262507519/250000000000000000:ℚ) (4574853089599,4580325834789), powerIntervalFromScaled (324399059281503949/500000000000000000:ℚ) (5280049014471,5285206862731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000)⟩,⟨powerIntervalFromScaled (84295057648697593/200000000000000000:ℚ) (2793136574868,2798588183814), powerIntervalFromScaled (474360336329388703/1000000000000000000:ℚ) (3325632517536,3331234651104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278)⟩,⟨powerIntervalFromScaled (53717994310097593/200000000000000000:ℚ) (1436242553390,1440509860687), powerIntervalFromScaled (324207472857188703/1000000000000000000:ℚ) (1896188910468,1901015203232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20482328284256,20552378112755), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20815478049572,20888272045598)⟩,⟨powerIntervalFromScaled (120606964999337593/200000000000000000:ℚ) (4739620102242,4745033271510), powerIntervalFromScaled (664264342689188703/1000000000000000000:ℚ) (5466903251708,5471952691223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117)⟩,⟨powerIntervalFromScaled (53576559824058131/125000000000000000:ℚ) (2863238848932,2868718565448), powerIntervalFromScaled (241264066055340721/500000000000000000:ℚ) (3410508473834,3416121962981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (34949507095533131/125000000000000000:ℚ) (1523962903594,1528352315060), powerIntervalFromScaled (168173578441990721/500000000000000000:ℚ) (2001928671424,2006857600801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20815478049572,20888272045598), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21151444439157,21227031729623)⟩,⟨powerIntervalFromScaled (77124959167195631/125000000000000000:ℚ) (4902534030960,4907879685065), powerIntervalFromScaled (339707835230640721/500000000000000000:ℚ) (5651973430820,5656905875148)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (73/128:ℚ) (3057723414695,3074943002071)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19332582881384,19393364756405)⟩,⟨powerIntervalFromScaled (445395233001555401/1000000000000000000:ℚ) (3030271544522,3035807769419), powerIntervalFromScaled (238360469933275019/500000000000000000:ℚ) (3350091881986,3355697624020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (271275118279/205579776000:ℚ) (17902022691976,17951733775065)⟩,⟨powerIntervalFromScaled (300331454781855401/1000000000000000000:ℚ) (1693710989422,1698315095771), powerIntervalFromScaled (166278920866275019/500000000000000000:ℚ) (1968724309479,1973621951403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21151444439157,21227031729623), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21320484539988,21397486980372)⟩,⟨powerIntervalFromScaled (640696196515155401/1000000000000000000:ℚ) (5183006327829,5188216513847), powerIntervalFromScaled (338566581131625019/500000000000000000:ℚ) (5623966109852,5628916861629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3057723414695,3074943002071), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19332582881384,19393364756405), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367)⟩,⟨powerIntervalFromScaled (224379806687096701/500000000000000000:ℚ) (3064121868081,3069667803012), powerIntervalFromScaled (96080135536991909/200000000000000000:ℚ) (3388334544231,3393945381691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (17902022691976,17951733775065), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061)⟩,⟨powerIntervalFromScaled (152851797216696701/500000000000000000:ℚ) (1738623584885,1743280026234), powerIntervalFromScaled (67655352810871909/200000000000000000:ℚ) (2018905804995,2023850404910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21320484539988,21397486980372), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21490229601372,21568659569334)⟩,⟨powerIntervalFromScaled (323774889617296701/500000000000000000:ℚ) (5265058920500,5270225032567), powerIntervalFromScaled (136871909036331909/200000000000000000:ℚ) (5712790464934,5717682426480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (75/128:ℚ) (3237175387809,3254525786024)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19602347300124,19665274940977)⟩,⟨powerIntervalFromScaled (56502801781557443/125000000000000000:ℚ) (3097065801769,3102620637563), powerIntervalFromScaled (30248666218512421/62500000000000000:ℚ) (3425653687098,3431268860614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18212571674547,18264640863736)⟩,⟨powerIntervalFromScaled (38874391211669943/125000000000000000:ℚ) (1783231295319,1787937958382), powerIntervalFromScaled (21494703235756171/62500000000000000:ℚ) (2068778645895,2073768023612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21490229601372,21568659569334), powerIntervalFromScaled (99015454071/68526592000:ℚ) (21660679889569,21740549794545)⟩,⟨powerIntervalFromScaled (81790417721632443/125000000000000000:ℚ) (5346560859902,5351681259392), powerIntervalFromScaled (43219134053312421/62500000000000000:ℚ) (5801074533808,5805905971802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3237175387809,3254525786024), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19602347300124,19665274940977), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675)⟩,⟨powerIntervalFromScaled (22759172481634309/50000000000000000:ℚ) (3129090411626,3134653386179), powerIntervalFromScaled (487454676359666879/1000000000000000000:ℚ) (3462035356022,3467654158214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18212571674547,18264640863736), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (15810294353749309/50000000000000000:ℚ) (1827512702545,1832267530524), powerIntervalFromScaled (349473109874266879/1000000000000000000:ℚ) (2118320884123,2123352921072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (21660679889569,21740549794545), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21831835669938,21913157953038)⟩,⟨powerIntervalFromScaled (33050835428859309/50000000000000000:ℚ) (5427493502838,5432566630445), powerIntervalFromScaled (698572763995966879/1000000000000000000:ℚ) (5888798857110,5893568122001)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (77/128:ℚ) (3422018823668,3439454642485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675), powerIntervalFromScaled (71279023723/51394944000:ℚ) (19874070480185,19939177481376)⟩,⟨powerIntervalFromScaled (91648507174941807/200000000000000000:ℚ) (3160183175604,3165753572500), powerIntervalFromScaled (245414260998193767/500000000000000000:ℚ) (3497466004948,3503087779062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18525919421039,18580393720888)⟩,⟨powerIntervalFromScaled (64267139079541807/200000000000000000:ℚ) (1871446988079,1876247980296), powerIntervalFromScaled (177475072973793767/500000000000000000:ℚ) (2167511146846,2172583785658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21831835669938,21913157953038), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22003697206941,22086484340859)⟩,⟨powerIntervalFromScaled (133525941283081807/200000000000000000:ℚ) (5507838549271,5512862924170), powerIntervalFromScaled (352779603972343767/500000000000000000:ℚ) (5975944316940,5980649842127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3422018823668,3439454642485), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (19874070480185,19939177481376), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472)⟩,⟨powerIntervalFromScaled (230599745821387049/500000000000000000:ℚ) (3190331978120,3195909125256), powerIntervalFromScaled (123524998180245827/250000000000000000:ℚ) (3531932490932,3537556629459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18525919421039,18580393720888), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360)⟩,⟨powerIntervalFromScaled (163192192864087049/500000000000000000:ℚ) (1915013909910,1919859121394), powerIntervalFromScaled (90086542527445827/250000000000000000:ℚ) (2216328615247,2221439859281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22003697206941,22086484340859), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22176264764151,22260529253069)⟩,⟨powerIntervalFromScaled (337081082159187049/500000000000000000:ℚ) (5587578034796,5592552253797), powerIntervalFromScaled (178116321145170827/250000000000000000:ℚ) (6062492129510,6067132430512)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (79/128:ℚ) (3612269354260,3629743660873)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20147753706065,20215073814832)⟩,⟨powerIntervalFromScaled (464054137848212663/1000000000000000000:ℚ) (3219525104966,3225108373150), powerIntervalFromScaled (248634443688078533/500000000000000000:ℚ) (3565422069063,3571048012353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18842068205885,18898994890521)⟩,⟨powerIntervalFromScaled (331351791323312663/1000000000000000000:ℚ) (1958193780958,1963081321977), powerIntervalFromScaled (182830497472528533/500000000000000000:ℚ) (2264753004782,2269900917617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22176264764151,22260529253069), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22349538604262,22435292983751)⟩,⟨powerIntervalFromScaled (680613913522112663/1000000000000000000:ℚ) (5666694323470,5671617060162), powerIntervalFromScaled (359645402134028533/500000000000000000:ℚ) (6148423838145,6152997511760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3612269354260,3629743660873), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20147753706065,20215073814832), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808)⟩,⟨powerIntervalFromScaled (233403148796760337/500000000000000000:ℚ) (3247751238516,3253340040066), powerIntervalFromScaled (25016750363512703/50000000000000000:ℚ) (3597922387698,3603549622557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18842068205885,18898994890521), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (168118873787760337/500000000000000000:ℚ) (2000967449049,2005895484609), powerIntervalFromScaled (18544721772067703/50000000000000000:ℚ) (2312764546775,2317947251668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22349538604262,22435292983751), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22523518989086,22610775826018)⟩,⟨powerIntervalFromScaled (343492393706610337/500000000000000000:ℚ) (5745170100970,5750040104863), powerIntervalFromScaled (36301778989562703/50000000000000000:ℚ) (6233721306592,6238227030053)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808), powerIntervalFromScaled (962806773/685265920:ℚ) (20423398254728,20492965370237)⟩,⟨powerIntervalFromScaled (93891159223991459/200000000000000000:ℚ) (3274999453267,3280593240593), powerIntervalFromScaled (251649078058565257/500000000000000000:ℚ) (3629421483996,3635049542276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382)⟩,⟨powerIntervalFromScaled (68208418392031459/200000000000000000:ℚ) (2043316278286,2048283027582), powerIntervalFromScaled (188023154465815257/500000000000000000:ℚ) (2360343971266,2365559650563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22523518989086,22610775826018), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22698206179568,22786978072019)⟩,⟨powerIntervalFromScaled (138654924295111459/200000000000000000:ℚ) (5822988368062,5827804463716), powerIntervalFromScaled (366349713147665257/500000000000000000:ℚ) (6318366712644,6322803242763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20423398254728,20492965370237), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20561956422119,20632659800445)⟩,⟨powerIntervalFromScaled (236001230377710047/500000000000000000:ℚ) (3301259211655,3306857475837), powerIntervalFromScaled (31634883748619609/62500000000000000:ℚ) (3659907779729,3665536236904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021)⟩,⟨powerIntervalFromScaled (172882331992260047/500000000000000000:ℚ) (2085222131682,2090225867520), powerIntervalFromScaled (23819777189719609/62500000000000000:ℚ) (2407472490955,2412719385484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22698206179568,22786978072019), powerIntervalFromScaled (50809020109/34263296000:ℚ) (22873600435790,22963900012949)⟩,⟨powerIntervalFromScaled (349741626619710047/500000000000000000:ℚ) (5900132434372,5904893520523), powerIntervalFromScaled (46205135076769609/62500000000000000:ℚ) (6402342542041,6406708714351)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20561956422119,20632659800445), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20701005395702,20772853568252)⟩,⟨powerIntervalFromScaled (474446120865903297/1000000000000000000:ℚ) (3326520360172,3332122629521), powerIntervalFromScaled (508914767205004889/1000000000000000000:ℚ) (3689370077354,3694998551092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241)⟩,⟨powerIntervalFromScaled (350405305138803297/1000000000000000000:ℚ) (2126667354963,2131706403144), powerIntervalFromScaled (386104635603904889/1000000000000000000:ℚ) (2454131786202,2459408194627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (22873600435790,22963900012949), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23049702016972,23141541939050)⟩,⟨powerIntervalFromScaled (705610522233003297/1000000000000000000:ℚ) (5976585912437,5981290961116), powerIntervalFromScaled (745783604284804889/1000000000000000000:ℚ) (6485631582634,6489926310520)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20701005395702,20772853568252), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969)⟩,⟨powerIntervalFromScaled (238393303903278021/500000000000000000:ℚ) (3350773125727,3356378964346), powerIntervalFromScaled (255783924193768511/500000000000000000:ℚ) (3717797556352,3723425705069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (177481929424378021/500000000000000000:ℚ) (2167634761433,2172707500109), powerIntervalFromScaled (195505367332818511/500000000000000000:ℚ) (2500303990974,2505608269128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23049702016972,23141541939050), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23226511181486,23319904139620)⟩,⟨powerIntervalFromScaled (355828134966778021/500000000000000000:ℚ) (6052332712003,6056980767650), powerIntervalFromScaled (376101788676318511/500000000000000000:ℚ) (6568216918815,6572439192638)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969), powerIntervalFromScaled (4302470131/3023232000:ℚ) (20980576391164,21054739821408)⟩,⟨powerIntervalFromScaled (95804750975279633/200000000000000000:ℚ) (3374008112294,3379617118621), powerIntervalFromScaled (102823439259987513/200000000000000000:ℚ) (3745179769811,3750807291223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163)⟩,⟨powerIntervalFromScaled (71888034086039633/200000000000000000:ℚ) (2208107617821,2213212476826), powerIntervalFromScaled (79166911675087513/200000000000000000:ℚ) (2545971679669,2551302239858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23226511181486,23319904139620), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23404028186855,23498986903023)⟩,⟨powerIntervalFromScaled (143524067944599633/200000000000000000:ℚ) (6127357034603,6131947213173), powerIntervalFromScaled (151708380892287513/200000000000000000:ℚ) (6650081926187,6654230812407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (20980576391164,21054739821408), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21121098726772,21196432657879)⟩,⟨powerIntervalFromScaled (96231479454835289/200000000000000000:ℚ) (3396216297800,3401828103147), powerIntervalFromScaled (516562625851107777/1000000000000000000:ℚ) (3771506641248,3777133270907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (72766817409095289/200000000000000000:ℚ) (2248069631042,2253205091192), powerIntervalFromScaled (400575934964607777/1000000000000000000:ℚ) (2591117854761,2596473165045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23404028186855,23498986903023), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23582253289762,23678790516690)⟩,⟨powerIntervalFromScaled (144700515368655289/200000000000000000:ℚ) (6201643368350,6206174856417), powerIntervalFromScaled (764798411732207777/1000000000000000000:ℚ) (6731210266455,6735284906746)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21121098726772,21196432657879), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21262112496034,21338625534200)⟩,⟨powerIntervalFromScaled (19327494882166877/40000000000000000:ℚ) (3417389031236,3423003298321), powerIntervalFromScaled (518903954036368239/1000000000000000000:ℚ) (3796768461653,3802393971481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765)⟩,⟨powerIntervalFromScaled (14725818306394877/40000000000000000:ℚ) (2287504935768,2292669528144), powerIntervalFromScaled (405234694692868239/1000000000000000000:ℚ) (2635725935185,2641104518640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23582253289762,23678790516690), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23761186746056,23859315267127)⟩,⟨powerIntervalFromScaled (29172113134126877/40000000000000000:ℚ) (6275176482955,6279648536812), powerIntervalFromScaled (770972927329068239/1000000000000000000:ℚ) (6811585882542,6815585492899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21262112496034,21338625534200), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692)⟩,⟨powerIntervalFromScaled (242556759042938767/500000000000000000:ℚ) (3437518030031,3443134451498), powerIntervalFromScaled (521140999889708643/1000000000000000000:ℚ) (3820955886758,3826580083567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (186187066500788767/500000000000000000:ℚ) (2326398082799,2331590388001), powerIntervalFromScaled (409810669801408643/1000000000000000000:ℚ) (2679779745427,2685180179385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23761186746056,23859315267127), powerIntervalFromScaled (12981103543/8565824000:ℚ) (23940828810755,24040561439924)⟩,⟨powerIntervalFromScaled (367510471544038767/500000000000000000:ℚ) (6347941424980,6352353369726), powerIntervalFromScaled (777065281412908643/1000000000000000000:ℚ) (6891192993910,6895116863756)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21688103960989,21768206143032)⟩,⟨powerIntervalFromScaled (474453977879667093/1000000000000000000:ℚ) (3326601681584,3332203963352), powerIntervalFromScaled (537642988423416347/1000000000000000000:ℚ) (4000900855412,4006508033351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (364038267387667093/1000000000000000000:ℚ) (2249932235850,2255069095641), powerIntervalFromScaled (431055062527116347/1000000000000000000:ℚ) (2887358607489,2892847384582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (23940828810755,24040561439924), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24302239781341,24405219190402)⟩,⟨powerIntervalFromScaled (728175073485467093/1000000000000000000:ℚ) (6260857400637,6265341131787), powerIntervalFromScaled (801344293160416347/1000000000000000000:ℚ) (7211386007658,7214991211592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21688103960989,21768206143032), powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729)⟩,⟨powerIntervalFromScaled (477478547730079063/1000000000000000000:ℚ) (3357954073444,3363560917291), powerIntervalFromScaled (270847115754328977/500000000000000000:ℚ) (4045484128722,4051085155622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (371773669241079063/1000000000000000000:ℚ) (2320862454675,2326050876641), powerIntervalFromScaled (219967428863778977/500000000000000000:ℚ) (2975591532828,2981110848299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24302239781341,24405219190402), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24666488225309,24772766034710)⟩,⟨powerIntervalFromScaled (738892129765279063/1000000000000000000:ℚ) (6397356956657,6401727353259), powerIntervalFromScaled (406630587603378977/500000000000000000:ℚ) (7370253736318,7373692708898)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22262982050324,22347991365910)⟩,⟨powerIntervalFromScaled (480084623416717981/1000000000000000000:ℚ) (3385044371573,3390654796707), powerIntervalFromScaled (68165699803010229/125000000000000000:ℚ) (4085581938355,4091176791312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (379175298467217981/1000000000000000000:ℚ) (2389393478957,2394628567372), powerIntervalFromScaled (56060128540560229/125000000000000000:ℚ) (3061314313092,3066859464506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24666488225309,24772766034710), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25033576153540,25143204225140)⟩,⟨powerIntervalFromScaled (749277617667517981/1000000000000000000:ℚ) (6530536116144,6534791646180), powerIntervalFromScaled (103105860543385229/125000000000000000:ℚ) (7525773067492,7529044245568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22262982050324,22347991365910), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (482271003132233111/1000000000000000000:ℚ) (3407826004240,3413439184351), powerIntervalFromScaled (548535724493945817/1000000000000000000:ℚ) (4121134440848,4126723316385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (386242045893233111/1000000000000000000:ℚ) (2455421197033,2460698401674), powerIntervalFromScaled (456692312413445817/1000000000000000000:ℚ) (3144414202880,3149980894223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25033576153540,25143204225140), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25403505564181,25516535999874)⟩,⟨powerIntervalFromScaled (759330413453833111/1000000000000000000:ℚ) (6660289062702,6664428690451), powerIntervalFromScaled (836100142772545817/1000000000000000000:ℚ) (7677829070491,7680931444497)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (38084658023/25697472000:ℚ) (22845742808968,22935799313251)⟩,⟨powerIntervalFromScaled (484036509515277361/1000000000000000000:ℚ) (3426258158152,3431873396766), powerIntervalFromScaled (55132327307147577/100000000000000000:ℚ) (4152087344935,4157670634471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156)⟩,⟨powerIntervalFromScaled (392972826004577361/1000000000000000000:ℚ) (2518847156234,2524162258651), powerIntervalFromScaled (46456747526197577/100000000000000000:ℚ) (3224783858680,3230368186357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25403505564181,25516535999874), powerIntervalFromScaled (53783404277/34263296000:ℚ) (25776278442811,25892763583176)⟩,⟨powerIntervalFromScaled (769049417245977361/1000000000000000000:ℚ) (6786513950430,6790537121482), powerIntervalFromScaled (84701970006397577/100000000000000000:ℚ) (7826310753670,7829243852815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (22845742808968,22935799313251), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23140082226409,23232715208949)⟩,⟨powerIntervalFromScaled (485379988673182837/1000000000000000000:ℚ) (3440305755970,3445922461572), powerIntervalFromScaled (553686934400704847/1000000000000000000:ℚ) (4178391875982,4183970141063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (399366575981082837/1000000000000000000:ℚ) (2579578341550,2584927440938), powerIntervalFromScaled (472105308185504847/1000000000000000000:ℚ) (3302321136389,3307919574875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (25776278442811,25892763583176), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26151896762608,26271889185572)⟩,⟨powerIntervalFromScaled (778433552057482837/1000000000000000000:ℚ) (6909112799619,6913019425785), powerIntervalFromScaled (857604332063004847/1000000000000000000:ℚ) (7971110961739,7973874839092)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23140082226409,23232715208949), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482)⟩,⟨powerIntervalFromScaled (4571649900211721/10000000000000000:ℚ) (3149219613086,3154787446436), powerIntervalFromScaled (146429774364103119/250000000000000000:ℚ) (4540098569499,4545582733644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (3762869355483721/10000000000000000:ℚ) (2362573875359,2367791063839), powerIntervalFromScaled (128686471637453119/250000000000000000:ℚ) (3751942406627,3757569725896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26151896762608,26271889185572), powerIntervalFromScaled (2744939917/1713164800:ℚ) (26911677557385,27038843222131)⟩,⟨powerIntervalFromScaled (7583464436410721/10000000000000000:ℚ) (6647552494893,6651703671758), powerIntervalFromScaled (226586415405328119/250000000000000000:ℚ) (8648834828880,8650754425827)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24337194814867,24440489622571)⟩,⟨powerIntervalFromScaled (114121184222221119/250000000000000000:ℚ) (3142304663747,3147870850212), powerIntervalFromScaled (294359084013013171/500000000000000000:ℚ) (4574457026045,4579929903644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (96533254641096119/250000000000000000:ℚ) (2454398104224,2459674677187), powerIntervalFromScaled (264350397045413171/500000000000000000:ℚ) (3903059599958,3908677602705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (26911677557385,27038843222131), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27682863492012,27817415525713)⟩,⟨powerIntervalFromScaled (193545994321546119/250000000000000000:ℚ) (6853506600557,6857466502407), powerIntervalFromScaled (463205379170113171/500000000000000000:ℚ) (8932967943141,8934509069670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24337194814867,24440489622571), powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433)⟩,⟨powerIntervalFromScaled (454094128579508391/1000000000000000000:ℚ) (3118042446071,3123602669775), powerIntervalFromScaled (18437571149626369/31250000000000000:ℚ) (4589193776203,4594661691836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (394610161227908391/1000000000000000000:ℚ) (2534354935367,2539678929781), powerIntervalFromScaled (16915279408163869/31250000000000000:ℚ) (4041016802421,4046618479662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27682863492012,27817415525713), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28465469921638,28607623303773)⟩,⟨powerIntervalFromScaled (788660996294008391/1000000000000000000:ℚ) (7043532712453,7047307739679), powerIntervalFromScaled (29534950497563869/31250000000000000:ℚ) (9200533261337,9201705361662)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26192258149992,26312628991172)⟩,⟨powerIntervalFromScaled (382314310228344583/1000000000000000000:ℚ) (2418650960056,2423905050434), powerIntervalFromScaled (652774388162016861/1000000000000000000:ℚ) (5327887693864,5333018735404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (334040204967144583/1000000000000000000:ℚ) (1981692370927,1986602333458), powerIntervalFromScaled (627716789985316861/1000000000000000000:ℚ) (5028758350022,5034045990832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28465469921638,28607623303773), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30065004773089,30223013100825)⟩,⟨powerIntervalFromScaled (734099236879844583/1000000000000000000:ℚ) (6336194115925,6340615851428), powerIntervalFromScaled (1043812799127316861/1000000000000000000:ℚ) (10652425438703,10653456356858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26192258149992,26312628991172), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (181922907499487231/500000000000000000:ℚ) (2248176604082,2253312144681), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (169510248733937231/500000000000000000:ℚ) (2025461681701,2030412274369), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30065004773089,30223013100825), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (375560238654337231/500000000000000000:ℚ) (6554260496219,6558495126262), powerIntervalFromScaled (107670221706175469/100000000000000000:ℚ) (11150819750092,11152679705579)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T8Pack4Fast.wy smallRowParametersB0T8Pack4Fast.wz smallRowParametersB0T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7440001273129/8000000000000:ℚ),(6232809273129/8000000000000:ℚ),(-146757/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527)⟩,⟨powerIntervalFromScaled (199341592672635241/250000000000000000:ℚ) (7158604200326,7162263455338), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212)⟩,⟨powerIntervalFromScaled (172833650580510241/250000000000000000:ℚ) (5798950306630,5803783225124), powerIntervalFromScaled (438998268157149861/500000000000000000:ℚ) (8252482525578,8254906154272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (156463349699985241/250000000000000000:ℚ) (5006737390732,5012035504593), powerIntervalFromScaled (418609349342599861/500000000000000000:ℚ) (7692996728227,7696082010190)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527), powerIntervalFromScaled (310303069/1027898880:ℚ) (798828003040,808453273635)⟩,⟨powerIntervalFromScaled (903078936815332831/1000000000000000000:ℚ) (8602857302499,8604836814755), powerIntervalFromScaled (942783928455581887/1000000000000000000:ℚ) (9167005456263,9168224456390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1905085392263,1920114709776)⟩,⟨powerIntervalFromScaled (791912793201232831/1000000000000000000:ℚ) (7086446003501,7090178189347), powerIntervalFromScaled (837333459473481887/1000000000000000000:ℚ) (7694553434672,7697636959837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (719366674685232831/1000000000000000000:ℚ) (6149381219725,6153954140650), powerIntervalFromScaled (772034791876781887/1000000000000000000:ℚ) (6825439493565,6829426024860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (798828003040,808453273635), powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434)⟩,⟨powerIntervalFromScaled (912213748852482227/1000000000000000000:ℚ) (8731623500487,8733434272286), powerIntervalFromScaled (475453655855980749/500000000000000000:ℚ) (9283843258510,9284898015928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1905085392263,1920114709776), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936)⟩,⟨powerIntervalFromScaled (796217117002282227/1000000000000000000:ℚ) (7143378417135,7147053153808), powerIntervalFromScaled (420140786394830749/500000000000000000:ℚ) (7734578793713,7737616983974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (716226086479782227/1000000000000000000:ℚ) (6109791495054,6114395350911), powerIntervalFromScaled (383951189549330749/500000000000000000:ℚ) (6771577119492,6775614259826)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434), powerIntervalFromScaled (17464109261/51394944000:ℚ) (1025384976128,1036512847407)⟩,⟨powerIntervalFromScaled (926005155065767579/1000000000000000000:ℚ) (8927195086681,8928744041593), powerIntervalFromScaled (946073750462455561/1000000000000000000:ℚ) (9214265114268,9215417952141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2203620725242,2219473396700)⟩,⟨powerIntervalFromScaled (807709100136467579/1000000000000000000:ℚ) (7296098336400,7299615559323), powerIntervalFromScaled (830573019646455561/1000000000000000000:ℚ) (7603023008875,7606209008812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134)⟩,⟨powerIntervalFromScaled (723852557993067579/1000000000000000000:ℚ) (6206072348878,6210600294695), powerIntervalFromScaled (750728909447755561/1000000000000000000:ℚ) (6549217256403,6553456340282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (1025384976128,1036512847407), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061)⟩,⟨powerIntervalFromScaled (906008926086999/976562500000000:ℚ) (8952082334129,8953597499626), powerIntervalFromScaled (94756700161969719/100000000000000000:ℚ) (9235742138290,9236864786494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2203620725242,2219473396700), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2308221431549,2324315676814)⟩,⟨powerIntervalFromScaled (25226118788680843/31250000000000000:ℚ) (7289787993003,7293311821755), powerIntervalFromScaled (82974342670829719/100000000000000000:ℚ) (7591815408960,7595013841362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (11240907644595109/15625000000000000:ℚ) (6150030029061,6154602439763), powerIntervalFromScaled (74602209225179719/100000000000000000:ℚ) (6488693414774,6492985484989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1193015116235,1205097074192)⟩,⟨powerIntervalFromScaled (232151338753390787/250000000000000000:ℚ) (8964223992638,8965722635049), powerIntervalFromScaled (948167111847642411/1000000000000000000:ℚ) (9244377902451,9245488390092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2308221431549,2324315676814), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2415376988788,2431695362494)⟩,⟨powerIntervalFromScaled (201486381545840787/250000000000000000:ℚ) (7272594115555,7276135900945), powerIntervalFromScaled (828098144418142411/1000000000000000000:ℚ) (7569603827302,7572826824072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861)⟩,⟨powerIntervalFromScaled (178517693911665787/250000000000000000:ℚ) (6082669781656,6087294604051), powerIntervalFromScaled (740402754618542411/1000000000000000000:ℚ) (6416673519166,6421027515816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1193015116235,1205097074192), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (37142546540053967/40000000000000000:ℚ) (8963629882558,8965129334054), powerIntervalFromScaled (236969064953287333/250000000000000000:ℚ) (9240192130277,9241308513706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2415376988788,2431695362494), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991)⟩,⟨powerIntervalFromScaled (32153630680773967/40000000000000000:ℚ) (7244574754990,7248145669658), powerIntervalFromScaled (206410018139462333/250000000000000000:ℚ) (7536458591797,7539718059575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (28312516112153967/40000000000000000:ℚ) (6004143762710,6008828245199), powerIntervalFromScaled (183468390480887333/250000000000000000:ℚ) (6333318918463,6337743045224)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1374043015312,1387029299929)⟩,⟨powerIntervalFromScaled (463815061105835161/500000000000000000:ℚ) (8950330111267,8951847659218), powerIntervalFromScaled (946696855642979567/1000000000000000000:ℚ) (9223225105045,9224365357383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2637376748660,2654088699905)⟩,⟨powerIntervalFromScaled (400462091107035161/500000000000000000:ℚ) (7205805781858,7209416728174), powerIntervalFromScaled (822372312127879567/1000000000000000000:ℚ) (7492468037866,7495775566224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3639385389863,3656861255083)⟩,⟨powerIntervalFromScaled (350323463348135161/500000000000000000:ℚ) (5914627824419,5919378401682), powerIntervalFromScaled (726437385253279567/1000000000000000000:ℚ) (6238814673121,6243316282421)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883), powerIntervalFromScaled (29/128:ℚ) (435960096065,442481236748)⟩ ![
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1374043015312,1387029299929), powerIntervalFromScaled (8155017191/20557977600:ℚ) (1421405131206,1434608613252)⟩,⟨powerIntervalFromScaled (930649050013846973/1000000000000000000:ℚ) (8993362508205,8994821394840), powerIntervalFromScaled (188224582879129203/200000000000000000:ℚ) (9143174100247,9144426322677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2637376748660,2654088699905), powerIntervalFromScaled (36808004079/68526592000:ℚ) (2694482789589,2711281324560)⟩,⟨powerIntervalFromScaled (802981778883046973/1000000000000000000:ℚ) (7233149605187,7236732350120), powerIntervalFromScaled (162957908212169203/200000000000000000:ℚ) (7390709530474,7394126716667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3639385389863,3656861255083), powerIntervalFromScaled (21438513921/34263296000:ℚ) (3718187514411,3735662499812)⟩,⟨powerIntervalFromScaled (700543661357846973/1000000000000000000:ℚ) (5913341027739,5918092540103), powerIntervalFromScaled (142917735388109203/200000000000000000:ℚ) (6089183325731,6093803129632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/128:ℚ) (435960096065,442481236748), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (8155017191/20557977600:ℚ) (1421405131206,1434608613252), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557)⟩,⟨powerIntervalFromScaled (232372229364366197/250000000000000000:ℚ) (8976817871837,8978299349228), powerIntervalFromScaled (939895349699689007/1000000000000000000:ℚ) (9125574512153,9126851208575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36808004079/68526592000:ℚ) (2694482789589,2711281324560), powerIntervalFromScaled (371798021/685265920:ℚ) (2752232718171,2769112971260)⟩,⟨powerIntervalFromScaled (200220134071791197/250000000000000000:ℚ) (7205226124128,7208837666569), powerIntervalFromScaled (812587583861389007/1000000000000000000:ℚ) (7361244133792,7364692674535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/34263296000:ℚ) (3718187514411,3735662499812), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (174064353277216197/250000000000000000:ℚ) (5860009548683,5864799439051), powerIntervalFromScaled (710217111379189007/1000000000000000000:ℚ) (6034273686003,6038935461695)⟩⟩]))

private theorem firstLRRLLLChecked : firstLRRLLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def firstLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1568567778116,1582399255808)⟩,⟨powerIntervalFromScaled (923096774333663607/1000000000000000000:ℚ) (8885836069371,8887440942984), powerIntervalFromScaled (941683315756749171/1000000000000000000:ℚ) (9151212207268,9152453234694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2752232718171,2769112971260), powerIntervalFromScaled (1115394063/2015488000:ℚ) (2869667080966,2886695895323)⟩,⟨powerIntervalFromScaled (792667110382163607/1000000000000000000:ℚ) (7096412579642,7100134758732), powerIntervalFromScaled (813421275928749171/1000000000000000000:ℚ) (7372395681956,7375832377324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (649651937/1007744000:ℚ) (3959928915556,3977352518470)⟩,⟨powerIntervalFromScaled (683601448067463607/1000000000000000000:ℚ) (5703451115464,5708349358288), powerIntervalFromScaled (708856732102949171/1000000000000000000:ℚ) (6017219220854,6021893877593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1568567778116,1582399255808), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (114937775148443591/125000000000000000:ℚ) (8834804647389,8836478111903), powerIntervalFromScaled (937855366490869033/1000000000000000000:ℚ) (9096351489633,9097668709091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2015488000:ℚ) (2869667080966,2886695895323), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219)⟩,⟨powerIntervalFromScaled (98416618530168591/125000000000000000:ℚ) (7026030935240,7029823320413), powerIntervalFromScaled (807745436205869033/1000000000000000000:ℚ) (7296582866432,7300099581792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3959928915556,3977352518470), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (84215985459818591/125000000000000000:ℚ) (5582265454936,5587243069869), powerIntervalFromScaled (698719252746869033/1000000000000000000:ℚ) (5890621843508,5895389795110)⟩⟩])

private theorem firstLRRLLRChecked : firstLRRLLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split firstLRRLLL firstLRRLLR

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRRLLLChecked firstLRRLLRChecked

private def firstLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (7553774919/17131648000:ℚ) (1776682946041,1791291580840)⟩,⟨powerIntervalFromScaled (915026298272433071/1000000000000000000:ℚ) (8771393856201,8773151923282), powerIntervalFromScaled (37326052349757157/40000000000000000:ℚ) (9029080627009,9030490584255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219), powerIntervalFromScaled (19705295113/34263296000:ℚ) (3112293380855,3129557901328)⟩,⟨powerIntervalFromScaled (781199666223633071/1000000000000000000:ℚ) (6945385533628,6949257038575), powerIntervalFromScaled (32050994168217157/40000000000000000:ℚ) (7210463571731,7214069725361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (34431552661/51394944000:ℚ) (4294735314172,4311973083384)⟩,⟨powerIntervalFromScaled (662958148018033071/1000000000000000000:ℚ) (5451041640268,5456100666123), powerIntervalFromScaled (27507554302225157/40000000000000000:ℚ) (5753864109087,5758728169754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/17131648000:ℚ) (1776682946041,1791291580840), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1885864798222,1900833832452)⟩,⟨powerIntervalFromScaled (909672404887617781/1000000000000000000:ℚ) (8695738254482,8697596345020), powerIntervalFromScaled (927575135544946797/1000000000000000000:ℚ) (8949546937965,8951065550607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/34263296000:ℚ) (3112293380855,3129557901328), powerIntervalFromScaled (10038546567/17131648000:ℚ) (3237496275440,3254846864507)⟩,⟨powerIntervalFromScaled (774271101682117781/1000000000000000000:ℚ) (6854645177729,6858603995612), powerIntervalFromScaled (794014092063546797/1000000000000000000:ℚ) (7114221095738,7117925341309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/51394944000:ℚ) (4294735314172,4311973083384), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4467506074192,4484598947453)⟩,⟨powerIntervalFromScaled (651295893387517781/1000000000000000000:ℚ) (5310083603498,5315224698672), powerIntervalFromScaled (675769898731846797/1000000000000000000:ℚ) (5607259723395,5612221294179)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1885864798222,1900833832452), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (89180699747812523/100000000000000000:ℚ) (8444818895478,8447001480686), powerIntervalFromScaled (185017208606331027/200000000000000000:ℚ) (8914118035935,8915684703124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/17131648000:ℚ) (3237496275440,3254846864507), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947)⟩,⟨powerIntervalFromScaled (75350638442052523/100000000000000000:ℚ) (6585017085868,6589224425708), powerIntervalFromScaled (157984579061971027/200000000000000000:ℚ) (7060175748235,7063934207584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4467506074192,4484598947453), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (62077136187582523/100000000000000000:ℚ) (4946838228266,4952164079126), powerIntervalFromScaled (133384383086931027/200000000000000000:ℚ) (5499221009145,5504250699294)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2613351011141,2630024787883)⟩,⟨powerIntervalFromScaled (212593876768328823/250000000000000000:ℚ) (7872126224183,7875006219624), powerIntervalFromScaled (912989862714032919/1000000000000000000:ℚ) (8742592175790,8744388439179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947), powerIntervalFromScaled (1115394063/1713164800:ℚ) (4043501257797,4060890608272)⟩,⟨powerIntervalFromScaled (176822231258603823/250000000000000000:ℚ) (5997583649953,6002273045755), powerIntervalFromScaled (774872066860432919/1000000000000000000:ℚ) (6862500497639,6866451829103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/856582400:ℚ) (5579733501856,5595183584877)⟩,⟨powerIntervalFromScaled (138464906843478823/250000000000000000:ℚ) (4180315827868,4185893715500), powerIntervalFromScaled (642060935899632919/1000000000000000000:ℚ) (5199312117575,5204513702091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2613351011141,2630024787883), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (805821337400170121/1000000000000000000:ℚ) (7270939898485,7274483408205), powerIntervalFromScaled (433177449443062769/500000000000000000:ℚ) (8091465481179,8094085645378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1713164800:ℚ) (4043501257797,4060890608272), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (659320920160370121/1000000000000000000:ℚ) (5406951846240,5412037147719), powerIntervalFromScaled (361669937110262769/500000000000000000:ℚ) (6199584728366,6204117861267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/856582400:ℚ) (5579733501856,5595183584877), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (284858324907312769/500000000000000000:ℚ) (4358188522516,4363725747914)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587)⟩,⟨powerIntervalFromScaled (6812811220413/10000000000000:ℚ) (5674896597659,5679813900037), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373)⟩,⟨powerIntervalFromScaled (5321623814627/10000000000000:ℚ) (3940841921310,3946456183243), powerIntervalFromScaled (169665931617546177/250000000000000000:ℚ) (5642741809843,5647680312051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (1948955811/2141456000:ℚ) (8197584195539,8205309320064)⟩,⟨powerIntervalFromScaled (23996802187/78125000000:ℚ) (1750856877513,1755527264197), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (108938398489868973/200000000000000000:ℚ) (4078576432195,4084172407340), powerIntervalFromScaled (372174623462464839/500000000000000000:ℚ) (6467226396171,6471537053192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373), powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612)⟩,⟨powerIntervalFromScaled (79740187056988973/200000000000000000:ℚ) (2573233995825,2578579646888), powerIntervalFromScaled (297493678527264839/500000000000000000:ℚ) (4646548446196,4651996363744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/2141456000:ℚ) (8197584195539,8205309320064), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (23572506151828973/200000000000000000:ℚ) (425768712273,427828279591), powerIntervalFromScaled (184644264120764839/500000000000000000:ℚ) (2297997431707,2303169599320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829)⟩,⟨powerIntervalFromScaled (104383599070112667/250000000000000000:ℚ) (2754669649765,2760104696165), powerIntervalFromScaled (675904870166167169/1000000000000000000:ℚ) (5608913042726,5613873546212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708)⟩,⟨powerIntervalFromScaled (70138650473137667/250000000000000000:ℚ) (1531681751092,1536081530278), powerIntervalFromScaled (529499452940167169/1000000000000000000:ℚ) (3911766329622,3917383519698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247725129040267169/1000000000000000000:ℚ) (1274630713907,1278651180224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (151202040219800139/500000000000000000:ℚ) (1710993781828,1715618240345), powerIntervalFromScaled (155255138925189759/250000000000000000:ℚ) (4949769912653,4955094431650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (89995836210950139/500000000000000000:ℚ) (795446002917,798530429251), powerIntervalFromScaled (120876020181789759/250000000000000000:ℚ) (3420696143705,3426310777163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117075527688999861/500000000000000000:ℚ) (1172887010406,1176736202124)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (49931964204892689/250000000000000000:ℚ) (927500570805,930878445775), powerIntervalFromScaled (290236072555739663/500000000000000000:ℚ) (4480188935315,4485691827041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719)⟩,⟨powerIntervalFromScaled (24573709051542689/250000000000000000:ℚ) (325674248138,327383737947), powerIntervalFromScaled (229176809439389663/500000000000000000:ℚ) (3161314095739,3166884753760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (98011505804457311/250000000000000000:ℚ) (2510082699823,2515392712254)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405)⟩,⟨powerIntervalFromScaled (118458905533034743/500000000000000000:ℚ) (1193402924720,1197287704517), powerIntervalFromScaled (226442856371411233/500000000000000000:ℚ) (3105801371161,3111358477026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141)⟩,⟨powerIntervalFromScaled (74199711246234743/500000000000000000:ℚ) (598240927026,600822315748), powerIntervalFromScaled (176018056775461233/500000000000000000:ℚ) (2141294340221,2146345554646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (67499730040838767/500000000000000000:ℚ) (520240822434,522597247077), powerIntervalFromScaled (191292549951665257/500000000000000000:ℚ) (2421180260204,2426435967775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (204132581115183653/1000000000000000000:ℚ) (957853629741,961294721829), powerIntervalFromScaled (436616505301866889/1000000000000000000:ℚ) (2942518946401,2948027290376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126)⟩,⟨powerIntervalFromScaled (130110799867183653/1000000000000000000:ℚ) (492671905642,494944655510), powerIntervalFromScaled (348643804301766889/1000000000000000000:ℚ) (2110904547796,2115930312635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (178562454898333111/1000000000000000000:ℚ) (786139724729,789202264008), powerIntervalFromScaled (443223290752716347/1000000000000000000:ℚ) (3008483327549,3014012996960)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879)⟩,⟨powerIntervalFromScaled (24194319336572423/100000000000000000:ℚ) (1230959042785,1234907576700), powerIntervalFromScaled (366603699955517163/1000000000000000000:ℚ) (2273377363332,2278531639688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035)⟩,⟨powerIntervalFromScaled (17576646445012423/100000000000000000:ℚ) (768036286876,771055763947), powerIntervalFromScaled (293067575242917163/1000000000000000000:ℚ) (1633589375543,1638120561935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (275979923607582837/1000000000000000000:ℚ) (1494956913212,1499306827164), powerIntervalFromScaled (41938427059207577/100000000000000000:ℚ) (2772704785601,2778147698920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620)⟩,⟨powerIntervalFromScaled (57606977407446881/250000000000000000:ℚ) (1145461129548,1149261886584), powerIntervalFromScaled (3594115380725279/10000000000000000:ℚ) (2207847969872,2212952626453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480)⟩,⟨powerIntervalFromScaled (43123967310946881/250000000000000000:ℚ) (747033340355,750002037675), powerIntervalFromScaled (2936817230354279/10000000000000000:ℚ) (1638645374559,1643182821976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (2969147635015721/10000000000000000:ℚ) (1665344452723,1669914568302), powerIntervalFromScaled (111225133559828119/250000000000000000:ℚ) (3025304428337,3030839179908)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620), powerIntervalFromScaled (2569561949/2055797760:ℚ) (15975162270552,16010838074668)⟩,⟨powerIntervalFromScaled (127123493382136829/500000000000000000:ℚ) (1324476623739,1328576395990), powerIntervalFromScaled (322823645660766117/1000000000000000000:ℚ) (1884253401953,1889067551811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16507981539424,16547432283535)⟩,⟨powerIntervalFromScaled (100293782938786829/500000000000000000:ℚ) (933400054075,936790333673), powerIntervalFromScaled (265293769712266117/1000000000000000000:ℚ) (1410299529048,1414529174556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (347271610554433883/1000000000000000000:ℚ) (2098651700191,2103667015192), powerIntervalFromScaled (214046406535863171/500000000000000000:ℚ) (2858115739247,2863593491345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (2569561949/2055797760:ℚ) (15975162270552,16010838074668), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206)⟩,⟨powerIntervalFromScaled (9989247525359533/40000000000000000:ℚ) (1289897084687,1293942151940), powerIntervalFromScaled (79866887849278881/250000000000000000:ℚ) (1855408289605,1860192613975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16507981539424,16547432283535), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312)⟩,⟨powerIntervalFromScaled (8017791440935533/40000000000000000:ℚ) (932419436827,935807658485), powerIntervalFromScaled (66546406127478881/250000000000000000:ℚ) (1417303883854,1421543769115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (89380474064096119/250000000000000000:ℚ) (2190733850972,2195825061963), powerIntervalFromScaled (17585085260156467/40000000000000000:ℚ) (2972519544913,2978037865064)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206), powerIntervalFromScaled (21846117533/17131648000:ℚ) (16661256833559,16701808903570)⟩,⟨powerIntervalFromScaled (3835359751535253/15625000000000000:ℚ) (1257486298079,1261478803140), powerIntervalFromScaled (79089825802574129/250000000000000000:ℚ) (1828821745966,1833577972604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17106150309534,17149937148542)⟩,⟨powerIntervalFromScaled (3135159368766503/15625000000000000:ℚ) (933830329684,937221511767), powerIntervalFromScaled (66856042878674129/250000000000000000:ℚ) (1427049599748,1431303644276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (91882684870850871/250000000000000000:ℚ) (2281868711017,2287029203846), powerIntervalFromScaled (3522819690330811/7812500000000000:ℚ) (3085931504851,3091483392594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (21846117533/17131648000:ℚ) (16661256833559,16701808903570), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (965773494786029/4000000000000000:ℚ) (1227206961916,1231149206206), powerIntervalFromScaled (313499669551291609/1000000000000000000:ℚ) (1804471329609,1809201302953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17106150309534,17149937148542), powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029)⟩,⟨powerIntervalFromScaled (804819373742429/4000000000000000:ℚ) (937643362714,941042529220), powerIntervalFromScaled (269010321953791609/1000000000000000000:ℚ) (1439561907756,1443833981753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (377297318622008391/1000000000000000000:ℚ) (2371944577909,2377168073251), powerIntervalFromScaled (1847892971244771/4000000000000000:ℚ) (3198236291821,3203815136460)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (66837656473/51394944000:ℚ) (17362478259936,17408154125437)⟩,⟨powerIntervalFromScaled (237673098411483139/1000000000000000000:ℚ) (1199023403764,1202917838514), powerIntervalFromScaled (310889403637188853/1000000000000000000:ℚ) (1782336459491,1787042132032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17715480755654,17763787758969)⟩,⟨powerIntervalFromScaled (202109735058283139/1000000000000000000:ℚ) (943875006922,947287171286), powerIntervalFromScaled (270944970214588853/1000000000000000000:ℚ) (1454870945787,1459164852825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (386820828218011147/1000000000000000000:ℚ) (2460854688538,2466135237005), powerIntervalFromScaled (472783180563316861/1000000000000000000:ℚ) (3309323088991,3314922663712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (66837656473/51394944000:ℚ) (17362478259936,17408154125437), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007)⟩,⟨powerIntervalFromScaled (117076521412970909/500000000000000000:ℚ) (1172901706405,1176750923810), powerIntervalFromScaled (308529244014490241/1000000000000000000:ℚ) (1762398496321,1767081919914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17715480755654,17763787758969), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254)⟩,⟨powerIntervalFromScaled (101682936700620909/500000000000000000:ℚ) (952547593047,955977741733), powerIntervalFromScaled (273228994442690241/1000000000000000000:ℚ) (1473011727956,1477331187461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (396100478388609759/1000000000000000000:ℚ) (2548496920110,2553828896822), powerIntervalFromScaled (241674916598579091/500000000000000000:ℚ) (3419085342370,3424699797989)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007), powerIntervalFromScaled (135624268757/102789888000:ℚ) (17898339235801,17948022503360)⟩,⟨powerIntervalFromScaled (249072482695746313/1000000000000000000:ℚ) (1284877786796,1288914796410), powerIntervalFromScaled (289581163695727343/1000000000000000000:ℚ) (1604983071877,1609478380712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18179814651346,18231633898850)⟩,⟨powerIntervalFromScaled (220711343146746313/1000000000000000000:ℚ) (1074880546719,1078551972039), powerIntervalFromScaled (259024505712727343/1000000000000000000:ℚ) (1361379966295,1365536595671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595)⟩,⟨powerIntervalFromScaled (421974245662472657/1000000000000000000:ℚ) (2798019142966,2803472795996), powerIntervalFromScaled (471956275127753687/1000000000000000000:ℚ) (3300782369663,3306380555406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (135624268757/102789888000:ℚ) (17898339235801,17948022503360), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18078856276320,18129906977887)⟩,⟨powerIntervalFromScaled (61907219643731663/250000000000000000:ℚ) (1273899710549,1277918991895), powerIntervalFromScaled (144231538597847937/500000000000000000:ℚ) (1595843659972,1600327342457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18179814651346,18231633898850), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18335991497298,18389004935772)⟩,⟨powerIntervalFromScaled (55429770696606663/250000000000000000:ℚ) (1082133214519,1085818249200), powerIntervalFromScaled (130157767820597937/500000000000000000:ℚ) (1371408370763,1375580184501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (213278741879352063/500000000000000000:ℚ) (2842997034910,2848468907879), powerIntervalFromScaled (119231868544943337/250000000000000000:ℚ) (3352234633924,3357840679039)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18078856276320,18129906977887), powerIntervalFromScaled (45641190877/34263296000:ℚ) (18260322431825,18312756473722)⟩,⟨powerIntervalFromScaled (246248390488273841/1000000000000000000:ℚ) (1263430073940,1267432313143), powerIntervalFromScaled (143703915365489719/500000000000000000:ℚ) (1587233370720,1591706026666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18335991497298,18389004935772), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18492868259555,18547087666836)⟩,⟨powerIntervalFromScaled (222815271176873841/1000000000000000000:ℚ) (1090040287396,1093740074590), powerIntervalFromScaled (130847154316589719/500000000000000000:ℚ) (1382144524118,1386332469417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696)⟩,⟨powerIntervalFromScaled (215539706192660281/500000000000000000:ℚ) (2887599383188,2893088249171), powerIntervalFromScaled (481837263609126159/1000000000000000000:ℚ) (3403302607961,3408915259636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (45641190877/34263296000:ℚ) (18260322431825,18312756473722), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (244931117439223633/1000000000000000000:ℚ) (1253465883913,1257451780349), powerIntervalFromScaled (286415512101455417/1000000000000000000:ℚ) (1579150263226,1583612502693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18492868259555,18547087666836), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704)⟩,⟨powerIntervalFromScaled (224000026053923633/1000000000000000000:ℚ) (1098607064394,1102322735800), powerIntervalFromScaled (263160929328455417/1000000000000000000:ℚ) (1393594325242,1397799333714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (435539937672044583/1000000000000000000:ℚ) (2931814907275,2937319578830), powerIntervalFromScaled (486685537748976367/1000000000000000000:ℚ) (3453974502346,3459592551184)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (27644575301/20557977600:ℚ) (18626103891878,18681352547131)⟩,⟨powerIntervalFromScaled (24367715752104531/100000000000000000:ℚ) (1244004287443,1247974553183), powerIntervalFromScaled (285486208297282631/1000000000000000000:ℚ) (1571592536009,1576044978752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704), powerIntervalFromScaled (92577707229/68526592000:ℚ) (18808722667951,18865389480899)⟩,⟨powerIntervalFromScaled (22527346414424531/100000000000000000:ℚ) (1107839184001,1111571858751), powerIntervalFromScaled (264715501467482631/1000000000000000000:ℚ) (1405763973218,1409986959746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322)⟩,⟨powerIntervalFromScaled (439938966608617369/1000000000000000000:ℚ) (2975632558138,2981151886869), powerIntervalFromScaled (49147219189805469/100000000000000000:ℚ) (3504238752090,3509861031653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (27644575301/20557977600:ℚ) (18626103891878,18681352547131), powerIntervalFromScaled (23145421407/17131648000:ℚ) (18810420093671,18867100128313)⟩,⟨powerIntervalFromScaled (12124330396589767/50000000000000000:ℚ) (1235042574796,1238997934048), powerIntervalFromScaled (142310002757070037/500000000000000000:ℚ) (1564558529282,1569001804193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (18808722667951,18865389480899), powerIntervalFromScaled (371798021/274106368:ℚ) (18967700879001,19025609195807)⟩,⟨powerIntervalFromScaled (11331785059119767/50000000000000000:ℚ) (1117742621040,1121493404563), powerIntervalFromScaled (133179063953420037/500000000000000000:ℚ) (1418659964223,1422901825823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (222138203514829963/500000000000000000:ℚ) (3019041512831,3024574388943), powerIntervalFromScaled (24809856115215233/50000000000000000:ℚ) (3554084011633,3559709397988)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (18810420093671,18867100128313), powerIntervalFromScaled (139522180379/102789888000:ℚ) (18995687204980,19053814738055)⟩,⟨powerIntervalFromScaled (24135956499072211/100000000000000000:ℚ) (1226578182732,1230519371280), powerIntervalFromScaled (283816989166225191/1000000000000000000:ℚ) (1558046727129,1562481471679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (18967700879001,19025609195807), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19127380136192,19186541868691)⟩,⟨powerIntervalFromScaled (22808685192712211/100000000000000000:ℚ) (1128323683246,1132093666130), powerIntervalFromScaled (268088910633225191/1000000000000000000:ℚ) (1432289088214,1436550702881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447)⟩,⟨powerIntervalFromScaled (448552167600674809/1000000000000000000:ℚ) (3062031169363,3067576521207), powerIntervalFromScaled (50086022614847789/100000000000000000:ℚ) (3603499150075,3609126561326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (139522180379/102789888000:ℚ) (18995687204980,19053814738055), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944)⟩,⟨powerIntervalFromScaled (1201480620762651/5000000000000000:ℚ) (1218608697621,1222536462269), powerIntervalFromScaled (283077243899928769/1000000000000000000:ℚ) (1552055759614,1556482619296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19127380136192,19186541868691), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696)⟩,⟨powerIntervalFromScaled (1148135150886651/5000000000000000:ℚ) (1139589007568,1143379264407), powerIntervalFromScaled (269907950778728769/1000000000000000000:ℚ) (1446658425428,1450940650982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (452766157803571231/1000000000000000000:ℚ) (3104591141812,3110147935426), powerIntervalFromScaled (2527307007644849/5000000000000000:ℚ) (3652473246642,3658101642460)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944), powerIntervalFromScaled (46940494751/34263296000:ℚ) (19369075929918,19430147027513)⟩,⟨powerIntervalFromScaled (239296380022821271/1000000000000000000:ℚ) (1211131858497,1215046956507), powerIntervalFromScaled (282400853606618293/1000000000000000000:ℚ) (1546584404804,1551004032569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19448842907654,19510547339859)⟩,⟨powerIntervalFromScaled (231256348788221271/1000000000000000000:ℚ) (1151545556206,1155357144439), powerIntervalFromScaled (271815348634018293/1000000000000000000:ℚ) (1461775342698,1466079015613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197)⟩,⟨powerIntervalFromScaled (456918287923781707/1000000000000000000:ℚ) (3146711255694,3152278494332), powerIntervalFromScaled (510000547445578729/1000000000000000000:ℚ) (3700995586347,3706623967492)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170)⟩ ![
    ⟨⟨powerIntervalFromScaled (46940494751/34263296000:ℚ) (19369075929918,19430147027513), powerIntervalFromScaled (282292620443/205579776000:ℚ) (19463018120961,19524835266163)⟩,⟨powerIntervalFromScaled (123926734590897247/500000000000000000:ℚ) (1275605642463,1279627688159), powerIntervalFromScaled (27271602937840673/100000000000000000:ℚ) (1468931209282,1473244951079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19448842907654,19510547339859), powerIntervalFromScaled (188501596647/137053184000:ℚ) (19529647190514,19591994794335)⟩,⟨powerIntervalFromScaled (120568758182297247/500000000000000000:ℚ) (1224912753993,1228851143843), powerIntervalFromScaled (26473933160480673/100000000000000000:ℚ) (1405950788022,1410174049268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197), powerIntervalFromScaled (109791177353/68526592000:ℚ) (26908373536642,27035507782107)⟩,⟨powerIntervalFromScaled (47008034109319327/100000000000000000:ℚ) (3281433143588,3287028057431), powerIntervalFromScaled (251606891206302753/500000000000000000:ℚ) (3628523343564,3634151384172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (282292620443/205579776000:ℚ) (19463018120961,19524835266163), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19557198425809,19619765694262)⟩,⟨powerIntervalFromScaled (123716833966868801/500000000000000000:ℚ) (1272417539584,1276434416331), powerIntervalFromScaled (4256151286430453/15625000000000000:ℚ) (1466368881864,1470679024407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188501596647/137053184000:ℚ) (19529647190514,19591994794335), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19610626978759,19673620761117)⟩,⟨powerIntervalFromScaled (121024080624118801/500000000000000000:ℚ) (1231747492292,1235697345659), powerIntervalFromScaled (8304086730507781/31250000000000000:ℚ) (1413730239172,1417964906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (26908373536642,27035507782107), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (14754433101142219/31250000000000000:ℚ) (3302698561417,3308297061727), powerIntervalFromScaled (252702161111631199/500000000000000000:ℚ) (3651864399250,3657492789019)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19557198425809,19619765694262), powerIntervalFromScaled (5560625967/4030976000:ℚ) (19651616899204,19714938373056)⟩,⟨powerIntervalFromScaled (49405971042034073/200000000000000000:ℚ) (1269353288023,1273365185096), powerIntervalFromScaled (272087209945853717/1000000000000000000:ℚ) (1463934080285,1468240796355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19610626978759,19673620761117), powerIntervalFromScaled (189245192689/137053184000:ℚ) (19691782306975,19755425278900)⟩,⟨powerIntervalFromScaled (48596232925154073/200000000000000000:ℚ) (1238762750240,1242724309502), powerIntervalFromScaled (266744354650853717/1000000000000000000:ℚ) (1421697678869,1425943960406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27131766833745,27261029796769)⟩,⟨powerIntervalFromScaled (474187872852746283/1000000000000000000:ℚ) (3323847806838,3329449666366), powerIntervalFromScaled (101515857432225927/200000000000000000:ℚ) (3675087209696,3680715720504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (5560625967/4030976000:ℚ) (19651616899204,19714938373056), powerIntervalFromScaled (142120788127/102789888000:ℚ) (19746273595773,19810353363668)⟩,⟨powerIntervalFromScaled (61660510622830157/250000000000000000:ℚ) (1266412693746,1270419801448), powerIntervalFromScaled (5435932449353667/20000000000000000:ℚ) (1461626683835,1465930147007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189245192689/137053184000:ℚ) (19691782306975,19755425278900), powerIntervalFromScaled (1115394063/806195200:ℚ) (19773113209686,19837408386314)⟩,⟨powerIntervalFromScaled (60984135056680157/250000000000000000:ℚ) (1245959529391,1249933034225), powerIntervalFromScaled (5355601633811667/20000000000000000:ℚ) (1429854121272,1434112221496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27131766833745,27261029796769), powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226)⟩,⟨powerIntervalFromScaled (9524367419728333/20000000000000000:ℚ) (3344879677592,3350484673636), powerIntervalFromScaled (127434666241119843/250000000000000000:ℚ) (3698190516591,3703818925194)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047)⟩ ![
    ⟨⟨powerIntervalFromScaled (142120788127/102789888000:ℚ) (19746273595773,19810353363668), powerIntervalFromScaled (284891228191/205579776000:ℚ) (19841168570033,19906010727095)⟩,⟨powerIntervalFromScaled (61567560301941937/250000000000000000:ℚ) (1263595572846,1267598082473), powerIntervalFromScaled (271521930098854143/1000000000000000000:ℚ) (1459446581576,1463746966183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (19773113209686,19837408386314), powerIntervalFromScaled (189988788731/137053184000:ℚ) (19854619721356,19919570121919)⟩,⟨powerIntervalFromScaled (61228575431341937/250000000000000000:ℚ) (1253338850150,1257324537451), powerIntervalFromScaled (268837968707554143/1000000000000000000:ℚ) (1438200597845,1442470718376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27356127772228,27487537573411)⟩,⟨powerIntervalFromScaled (478233342729945857/1000000000000000000:ℚ) (3365792983567,3371400897942), powerIntervalFromScaled (127970610855958063/250000000000000000:ℚ) (3721173073657,3726801161659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (284891228191/205579776000:ℚ) (19841168570033,19906010727095), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (30739307842602401/125000000000000000:ℚ) (1260901751614,1264899855420), powerIntervalFromScaled (135631571498462769/500000000000000000:ℚ) (1457393672397,1461691153492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (19854619721356,19919570121919), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (30739307842602401/125000000000000000:ℚ) (1260901751614,1264899855420), powerIntervalFromScaled (134959013932312769/500000000000000000:ℚ) (1446738157224,1451020496530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27356127772228,27487537573411), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (240116388611287231/500000000000000000:ℚ) (3386586546679,3392197165688), powerIntervalFromScaled (64251326297835099/125000000000000000:ℚ) (3744033646553,3749661200375)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (205466528712757311/250000000000000000:ℚ) (7485661050213,7488975980162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705)⟩,⟨powerIntervalFromScaled (143490463043185241/250000000000000000:ℚ) (4406212344392,4411736669768), powerIntervalFromScaled (679992335533969547/1000000000000000000:ℚ) (5659056448774,5663984229536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1376121312079,1389117288668)⟩,⟨powerIntervalFromScaled (181433819394110241/250000000000000000:ℚ) (6229915491906,6234424285360), powerIntervalFromScaled (823274132676469547/1000000000000000000:ℚ) (7504600035069,7507894348263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (11939977356550403/20000000000000000:ℚ) (4669756393517,4675195910820), powerIntervalFromScaled (348173755112449861/500000000000000000:ℚ) (5861128974092,5865918066502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1376121312079,1389117288668), powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212)⟩,⟨powerIntervalFromScaled (15113132962978403/20000000000000000:ℚ) (6612775773576,6616958294824), powerIntervalFromScaled (423857668299399861/500000000000000000:ℚ) (7835800907698,7838723040567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (13803508892536403/20000000000000000:ℚ) (5784602928222,5789445815105), powerIntervalFromScaled (397716438254299861/500000000000000000:ℚ) (7132994482824,7136679749518)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120)⟩,⟨powerIntervalFromScaled (630232728466832831/1000000000000000000:ℚ) (5058540318567,5063813560946), powerIntervalFromScaled (678973840491881887/1000000000000000000:ℚ) (5646548491747,5651484498767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1905085392263,1920114709776)⟩,⟨powerIntervalFromScaled (791912793201232831/1000000000000000000:ℚ) (7086446003501,7090178189347), powerIntervalFromScaled (837333459473481887/1000000000000000000:ℚ) (7694553434672,7697636959837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (719366674685232831/1000000000000000000:ℚ) (6149381219725,6153954140650), powerIntervalFromScaled (772034791876781887/1000000000000000000:ℚ) (6825439493565,6829426024860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (631798378671382227/1000000000000000000:ℚ) (5077102033274,5082366166146), powerIntervalFromScaled (339422369333030749/500000000000000000:ℚ) (5644963652779,5649900699099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1905085392263,1920114709776), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936)⟩,⟨powerIntervalFromScaled (796217117002282227/1000000000000000000:ℚ) (7143378417135,7147053153808), powerIntervalFromScaled (420140786394830749/500000000000000000:ℚ) (7734578793713,7737616983974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (716226086479782227/1000000000000000000:ℚ) (6109791495054,6114395350911), powerIntervalFromScaled (383951189549330749/500000000000000000:ℚ) (6771577119492,6775614259826)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512)⟩,⟨powerIntervalFromScaled (642028188255267579/1000000000000000000:ℚ) (5198920658079,5204122450012), powerIntervalFromScaled (666342154188355561/1000000000000000000:ℚ) (5492165508212,5497199534794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2203620725242,2219473396700)⟩,⟨powerIntervalFromScaled (807709100136467579/1000000000000000000:ℚ) (7296098336400,7299615559323), powerIntervalFromScaled (830573019646455561/1000000000000000000:ℚ) (7603023008875,7606209008812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134)⟩,⟨powerIntervalFromScaled (723852557993067579/1000000000000000000:ℚ) (6206072348878,6210600294695), powerIntervalFromScaled (750728909447755561/1000000000000000000:ℚ) (6549217256403,6553456340282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512), powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055)⟩,⟨powerIntervalFromScaled (10005696442401359/15625000000000000:ℚ) (5179046605981,5184258868981), powerIntervalFromScaled (66422263298459719/100000000000000000:ℚ) (5466396525381,5471446272237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2203620725242,2219473396700), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2308221431549,2324315676814)⟩,⟨powerIntervalFromScaled (25226118788680843/31250000000000000:ℚ) (7289787993003,7293311821755), powerIntervalFromScaled (82974342670829719/100000000000000000:ℚ) (7591815408960,7595013841362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (11240907644595109/15625000000000000:ℚ) (6150030029061,6154602439763), powerIntervalFromScaled (74602209225179719/100000000000000000:ℚ) (6488693414774,6492985484989)⟩⟩])

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4094224689986,4111589249932)⟩,⟨powerIntervalFromScaled (159489034359890787/250000000000000000:ℚ) (5150318268485,5155545461527), powerIntervalFromScaled (661359271713442411/1000000000000000000:ℚ) (5431646135154,5436716787284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2308221431549,2324315676814), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2415376988788,2431695362494)⟩,⟨powerIntervalFromScaled (201486381545840787/250000000000000000:ℚ) (7272594115555,7276135900945), powerIntervalFromScaled (828098144418142411/1000000000000000000:ℚ) (7569603827302,7572826824072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861)⟩,⟨powerIntervalFromScaled (178517693911665787/250000000000000000:ℚ) (6082669781656,6087294604051), powerIntervalFromScaled (740402754618542411/1000000000000000000:ℚ) (6416673519166,6421027515816)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (33/128:ℚ) (572600044167,580414612228)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4094224689986,4111589249932), powerIntervalFromScaled (33892978889/51394944000:ℚ) (4154220223903,4171551621818)⟩,⟨powerIntervalFromScaled (25633895861465967/40000000000000000:ℚ) (5184812038839,5190021276178), powerIntervalFromScaled (653695996620731577/1000000000000000000:ℚ) (5338995460181,5344120183306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2415376988788,2431695362494), powerIntervalFromScaled (7064162399/13705318400:ℚ) (2469914732099,2486338443785)⟩,⟨powerIntervalFromScaled (32374748573597967/40000000000000000:ℚ) (7318239354234,7321733333492), powerIntervalFromScaled (821580766740531577/1000000000000000000:ℚ) (7481824767730,7485143864905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861), powerIntervalFromScaled (12343386803/20557977600:ℚ) (3408300158396,3425731296179)⟩,⟨powerIntervalFromScaled (28617177164021967/40000000000000000:ℚ) (6099762089710,6104373720309), powerIntervalFromScaled (729814256106231577/1000000000000000000:ℚ) (6281673548299,6286140287294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (572600044167,580414612228), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/51394944000:ℚ) (4154220223903,4171551621818), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (159760083672765167/250000000000000000:ℚ) (5163244430460,5168464936029), powerIntervalFromScaled (162938937261587333/250000000000000000:ℚ) (5315619142912,5320757122028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7064162399/13705318400:ℚ) (2469914732099,2486338443785), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991)⟩,⟨powerIntervalFromScaled (202018858223640167/250000000000000000:ℚ) (7300983743392,7304495846421), powerIntervalFromScaled (205046574556687333/250000000000000000:ℚ) (7463086355620,7466425764505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/20557977600:ℚ) (3408300158396,3425731296179), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (178011892169765167/250000000000000000:ℚ) (6057245864174,6061890172880), powerIntervalFromScaled (181586938899262333/250000000000000000:ℚ) (6237678393365,6242180921044)⟩⟩]))

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (31/128:ℚ) (501834064662,509000982685)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (2290581401/3426329600:ℚ) (4275589569254,4292841393150)⟩,⟨powerIntervalFromScaled (318524456444785161/500000000000000000:ℚ) (5139510069511,5144742816229), powerIntervalFromScaled (324815583766215461/500000000000000000:ℚ) (5290059935180,5295212228349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991), powerIntervalFromScaled (36064408037/68526592000:ℚ) (2580913876707,2597534448857)⟩,⟨powerIntervalFromScaled (403289803659435161/500000000000000000:ℚ) (7281042082921,7284575053320), powerIntervalFromScaled (409294664756415461/500000000000000000:ℚ) (7441645440670,7445008002519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (63016237889/102789888000:ℚ) (3561470791062,3578939575420)⟩,⟨powerIntervalFromScaled (354219547331285161/500000000000000000:ℚ) (6011986612171,6016665206248), powerIntervalFromScaled (361327201319115461/500000000000000000:ℚ) (6190914030963,6195454080201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (501834064662,509000982685), powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/3426329600:ℚ) (4275589569254,4292841393150), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4336964070763,4354169413879)⟩,⟨powerIntervalFromScaled (126974705359139047/200000000000000000:ℚ) (5113623515939,5118869422836), powerIntervalFromScaled (647322700051779567/1000000000000000000:ℚ) (5262333625414,5267501232894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36064408037/68526592000:ℚ) (2580913876707,2597534448857), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2637376748660,2654088699905)⟩,⟨powerIntervalFromScaled (160976319638619047/200000000000000000:ℚ) (7258426337678,7261982872713), powerIntervalFromScaled (816790269306479567/1000000000000000000:ℚ) (7417515092460,7420903598609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/102789888000:ℚ) (3561470791062,3578939575420), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3639385389863,3656861255083)⟩,⟨powerIntervalFromScaled (140920868535059047/200000000000000000:ℚ) (5964009450086,5968723820017), powerIntervalFromScaled (718734577870979567/1000000000000000000:ℚ) (6141406485460,6145985669142)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883), powerIntervalFromScaled (29/128:ℚ) (435960096065,442481236748)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4336964070763,4354169413879), powerIntervalFromScaled (34824463141/51394944000:ℚ) (4398798914745,4415953269017)⟩,⟨powerIntervalFromScaled (632514584437346973/1000000000000000000:ℚ) (5085600386448,5090860313966), powerIntervalFromScaled (128966161770109203/200000000000000000:ℚ) (5232457070913,5237640930478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2637376748660,2654088699905), powerIntervalFromScaled (36808004079/68526592000:ℚ) (2694482789589,2711281324560)⟩,⟨powerIntervalFromScaled (802981778883046973/1000000000000000000:ℚ) (7233149605187,7236732350120), powerIntervalFromScaled (162957908212169203/200000000000000000:ℚ) (7390709530474,7394126716667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3639385389863,3656861255083), powerIntervalFromScaled (21438513921/34263296000:ℚ) (3718187514411,3735662499812)⟩,⟨powerIntervalFromScaled (700543661357846973/1000000000000000000:ℚ) (5913341027739,5918092540103), powerIntervalFromScaled (142917735388109203/200000000000000000:ℚ) (6089183325731,6093803129632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/128:ℚ) (435960096065,442481236748), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/51394944000:ℚ) (4398798914745,4415953269017), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507)⟩,⟨powerIntervalFromScaled (157493126740616197/250000000000000000:ℚ) (5055457363854,5060732109181), powerIntervalFromScaled (642155971345789007/1000000000000000000:ℚ) (5200448208166,5205649190467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36808004079/68526592000:ℚ) (2694482789589,2711281324560), powerIntervalFromScaled (371798021/685265920:ℚ) (2752232718171,2769112971260)⟩,⟨powerIntervalFromScaled (200220134071791197/250000000000000000:ℚ) (7205226124128,7208837666569), powerIntervalFromScaled (812587583861389007/1000000000000000000:ℚ) (7361244133792,7364692674535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/34263296000:ℚ) (3718187514411,3735662499812), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (174064353277216197/250000000000000000:ℚ) (5860009548683,5864799439051), powerIntervalFromScaled (710217111379189007/1000000000000000000:ℚ) (6034273686003,6038935461695)⟩⟩]))

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4587068890267,4604042891170)⟩,⟨powerIntervalFromScaled (620932410797463607/1000000000000000000:ℚ) (4948732852462,4954057842899), powerIntervalFromScaled (642535103637749171/1000000000000000000:ℚ) (5204981299454,5210179875089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2752232718171,2769112971260), powerIntervalFromScaled (1115394063/2015488000:ℚ) (2869667080966,2886695895323)⟩,⟨powerIntervalFromScaled (792667110382163607/1000000000000000000:ℚ) (7096412579642,7100134758732), powerIntervalFromScaled (813421275928749171/1000000000000000000:ℚ) (7372395681956,7375832377324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (649651937/1007744000:ℚ) (3959928915556,3977352518470)⟩,⟨powerIntervalFromScaled (683601448067463607/1000000000000000000:ℚ) (5703451115464,5708349358288), powerIntervalFromScaled (708856732102949171/1000000000000000000:ℚ) (6017219220854,6021893877593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4587068890267,4604042891170), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (76855641518868591/125000000000000000:ℚ) (4877283446755,4882640114083), powerIntervalFromScaled (636005255275769033/1000000000000000000:ℚ) (5127085541401,5132324629414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2015488000:ℚ) (2869667080966,2886695895323), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219)⟩,⟨powerIntervalFromScaled (98416618530168591/125000000000000000:ℚ) (7026030935240,7029823320413), powerIntervalFromScaled (807745436205869033/1000000000000000000:ℚ) (7296582866432,7300099581792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3959928915556,3977352518470), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (84215985459818591/125000000000000000:ℚ) (5582265454936,5587243069869), powerIntervalFromScaled (698719252746869033/1000000000000000000:ℚ) (5890621843508,5895389795110)⟩⟩])

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4844560710740,4861229089333)⟩,⟨powerIntervalFromScaled (608032547423133071/1000000000000000000:ℚ) (4797719356855,4803109415257), powerIntervalFromScaled (25150175618277157/40000000000000000:ℚ) (5041033884815,5046315623437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219), powerIntervalFromScaled (19705295113/34263296000:ℚ) (3112293380855,3129557901328)⟩,⟨powerIntervalFromScaled (781199666223633071/1000000000000000000:ℚ) (6945385533628,6949257038575), powerIntervalFromScaled (32050994168217157/40000000000000000:ℚ) (7210463571731,7214069725361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (34431552661/51394944000:ℚ) (4294735314172,4311973083384)⟩,⟨powerIntervalFromScaled (662958148018033071/1000000000000000000:ℚ) (5451041640268,5456100666123), powerIntervalFromScaled (27507554302225157/40000000000000000:ℚ) (5753864109087,5758728169754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4844560710740,4861229089333), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171)⟩,⟨powerIntervalFromScaled (600498748215717781/1000000000000000000:ℚ) (4710225300660,4715649748863), powerIntervalFromScaled (620787359075046797/1000000000000000000:ℚ) (4947026413287,4952352178734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/34263296000:ℚ) (3112293380855,3129557901328), powerIntervalFromScaled (10038546567/17131648000:ℚ) (3237496275440,3254846864507)⟩,⟨powerIntervalFromScaled (774271101682117781/1000000000000000000:ℚ) (6854645177729,6858603995612), powerIntervalFromScaled (794014092063546797/1000000000000000000:ℚ) (7114221095738,7117925341309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/51394944000:ℚ) (4294735314172,4311973083384), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4467506074192,4484598947453)⟩,⟨powerIntervalFromScaled (651295893387517781/1000000000000000000:ℚ) (5310083603498,5315224698672), powerIntervalFromScaled (675769898731846797/1000000000000000000:ℚ) (5607259723395,5612221294179)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (57874675519492523/100000000000000000:ℚ) (4460544616423,4466053383139), powerIntervalFromScaled (123212837614291027/200000000000000000:ℚ) (4891565254515,4896915717205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/17131648000:ℚ) (3237496275440,3254846864507), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947)⟩,⟨powerIntervalFromScaled (75350638442052523/100000000000000000:ℚ) (6585017085868,6589224425708), powerIntervalFromScaled (157984579061971027/200000000000000000:ℚ) (7060175748235,7063934207584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4467506074192,4484598947453), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (62077136187582523/100000000000000000:ℚ) (4946838228266,4952164079126), powerIntervalFromScaled (133384383086931027/200000000000000000:ℚ) (5499221009145,5504250699294)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896)⟩,⟨powerIntervalFromScaled (132863539393003823/250000000000000000:ℚ) (3933102292227,3938717365730), powerIntervalFromScaled (599973391548332919/1000000000000000000:ℚ) (4704143450244,4709570197140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947), powerIntervalFromScaled (1115394063/1713164800:ℚ) (4043501257797,4060890608272)⟩,⟨powerIntervalFromScaled (176822231258603823/250000000000000000:ℚ) (5997583649953,6002273045755), powerIntervalFromScaled (774872066860432919/1000000000000000000:ℚ) (6862500497639,6866451829103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/856582400:ℚ) (5579733501856,5595183584877)⟩,⟨powerIntervalFromScaled (138464906843478823/250000000000000000:ℚ) (4180315827868,4185893715500), powerIntervalFromScaled (642060935899632919/1000000000000000000:ℚ) (5199312117575,5204513702091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (273632268984312769/500000000000000000:ℚ) (4107044026873,4112635327731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1713164800:ℚ) (4043501257797,4060890608272), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (659320920160370121/1000000000000000000:ℚ) (5406951846240,5412037147719), powerIntervalFromScaled (361669937110262769/500000000000000000:ℚ) (6199584728366,6204117861267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/856582400:ℚ) (5579733501856,5595183584877), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (284858324907312769/500000000000000000:ℚ) (4358188522516,4363725747914)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830)⟩,⟨powerIntervalFromScaled (360421987017/1000000000000:ℚ) (2217017020953,2222128797534), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373)⟩,⟨powerIntervalFromScaled (5321623814627/10000000000000:ℚ) (3940841921310,3946456183243), powerIntervalFromScaled (169665931617546177/250000000000000000:ℚ) (5642741809843,5647680312051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (1948955811/2141456000:ℚ) (8197584195539,8205309320064)⟩,⟨powerIntervalFromScaled (23996802187/78125000000:ℚ) (1750856877513,1755527264197), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (47182601941628973/200000000000000000:ℚ) (1185938902850,1189810798129), powerIntervalFromScaled (211373124075614839/500000000000000000:ℚ) (2805579023119,2811035815387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373), powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612)⟩,⟨powerIntervalFromScaled (79740187056988973/200000000000000000:ℚ) (2573233995825,2578579646888), powerIntervalFromScaled (297493678527264839/500000000000000000:ℚ) (4646548446196,4651996363744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/2141456000:ℚ) (8197584195539,8205309320064), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (23572506151828973/200000000000000000:ℚ) (425768712273,427828279591), powerIntervalFromScaled (184644264120764839/500000000000000000:ℚ) (2297997431707,2303169599320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (32880544364112667/250000000000000000:ℚ) (500581390160,502878382559), powerIntervalFromScaled (366087938772667169/1000000000000000000:ℚ) (2268657600181,2273808400253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708)⟩,⟨powerIntervalFromScaled (70138650473137667/250000000000000000:ℚ) (1531681751092,1536081530278), powerIntervalFromScaled (529499452940167169/1000000000000000000:ℚ) (3911766329622,3917383519698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247725129040267169/1000000000000000000:ℚ) (1274630713907,1278651180224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (24857967230750139/500000000000000000:ℚ) (119063660153,119872900245), powerIntervalFromScaled (83582251297564759/250000000000000000:ℚ) (1984222057969,1989134408724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (89995836210950139/500000000000000000:ℚ) (795446002917,798530429251), powerIntervalFromScaled (120876020181789759/250000000000000000:ℚ) (3420696143705,3426310777163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117075527688999861/500000000000000000:ℚ) (1172887010406,1176736202124)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (20523184789517689/250000000000000000:ℚ) (249635880516,251048270324), powerIntervalFromScaled (30670332137004369/125000000000000000:ℚ) (1256727356673,1260718615720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532)⟩,⟨powerIntervalFromScaled (50200279431217689/250000000000000000:ℚ) (934867356371,938260712327), powerIntervalFromScaled (46866584685679369/125000000000000000:ℚ) (2350032720143,2355241378905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896)⟩,⟨powerIntervalFromScaled (4593473579445631/125000000000000000:ℚ) (76209300657,76779627558), powerIntervalFromScaled (62648728802882311/250000000000000000:ℚ) (1296488193523,1300543796288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (33092509450774981/500000000000000000:ℚ) (181642175986,182758690311), powerIntervalFromScaled (121401053952489663/500000000000000000:ℚ) (1237415425334,1241374741136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719)⟩,⟨powerIntervalFromScaled (85997174551024981/500000000000000000:ℚ) (743829350233,746790222191), powerIntervalFromScaled (180412177034639663/500000000000000000:ℚ) (2220671605056,2225786203329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (43852396945760337/500000000000000000:ℚ) (275233383839,276749294832), powerIntervalFromScaled (159173255160975019/500000000000000000:ℚ) (1845805145688,1850579388772)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (51795326331084743/500000000000000000:ℚ) (351905133541,353710419510), powerIntervalFromScaled (99545798431321979/500000000000000000:ℚ) (923142213611,926510887520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13416708432449,13435499587625)⟩,⟨powerIntervalFromScaled (101224211072034743/500000000000000000:ℚ) (946210838278,949627858415), powerIntervalFromScaled (152126156898521979/500000000000000000:ℚ) (1726453117869,1731095554770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478)⟩,⟨powerIntervalFromScaled (91391629917778021/500000000000000000:ℚ) (813724833447,816851765127), powerIntervalFromScaled (154000733420615257/500000000000000000:ℚ) (1757949891715,1762628304101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (20437535852632487/200000000000000000:ℚ) (344892343632,346672322088), powerIntervalFromScaled (100595985996261233/500000000000000000:ℚ) (937554818074,940953799439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13416708432449,13435499587625), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141)⟩,⟨powerIntervalFromScaled (38751565485352487/200000000000000000:ℚ) (886867830491,890158686964), powerIntervalFromScaled (149713444136311233/500000000000000000:ℚ) (1686185934517,1690781095191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (103742798629088767/500000000000000000:ℚ) (981169691814,984658341597), powerIntervalFromScaled (67445338993807513/200000000000000000:ℚ) (2009661316504,2014597410614)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (102461668595783653/1000000000000000000:ℚ) (346258304010,348043228916), powerIntervalFromScaled (204970586214120937/1000000000000000000:ℚ) (963663947227,967116971124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545)⟩,⟨powerIntervalFromScaled (186407134425283653/1000000000000000000:ℚ) (837652203198,840833826485), powerIntervalFromScaled (295948450770420937/1000000000000000000:ℚ) (1657349874931,1661910277796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546)⟩,⟨powerIntervalFromScaled (231257808429679063/1000000000000000000:ℚ) (1151556285637,1155367892926), powerIntervalFromScaled (365538501274816347/1000000000000000000:ℚ) (2263633145093,2268780227954)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687)⟩,⟨powerIntervalFromScaled (16086150024777271/125000000000000000:ℚ) (484746331589,486994594277), powerIntervalFromScaled (183781193717982019/1000000000000000000:ℚ) (820291560473,823433607965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545), powerIntervalFromScaled (41269580331/34263296000:ℚ) (14780254776432,14807779182228)⟩,⟨powerIntervalFromScaled (26086952493014771/125000000000000000:ℚ) (989628206023,993133897720), powerIntervalFromScaled (267169859441882019/1000000000000000000:ℚ) (1425046745136,1429297888116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692)⟩,⟨powerIntervalFromScaled (280747815171817981/1000000000000000000:ℚ) (1533239156613,1537641020429), powerIntervalFromScaled (44236346525285229/125000000000000000:ℚ) (2157968327564,2163033224452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (130503888760854183/1000000000000000000:ℚ) (494870725992,497150234643), powerIntervalFromScaled (186532488061466889/1000000000000000000:ℚ) (838483871334,841667376584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41269580331/34263296000:ℚ) (14780254776432,14807779182228), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126)⟩,⟨powerIntervalFromScaled (206486631202254183/1000000000000000000:ℚ) (974204216695,977678748857), powerIntervalFromScaled (266001724256966889/1000000000000000000:ℚ) (1415858671544,1420096448378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (292428513921233111/1000000000000000000:ℚ) (1628333628725,1632858281345), powerIntervalFromScaled (366847459417645817/1000000000000000000:ℚ) (2275609122411,2280765037321)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235)⟩,⟨powerIntervalFromScaled (13274485113012423/100000000000000000:ℚ) (507466126752,509784064713), powerIntervalFromScaled (189707979995822639/1000000000000000000:ℚ) (859640439768,862871398078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15345053120769,15376374926604)⟩,⟨powerIntervalFromScaled (20461916559322423/100000000000000000:ℚ) (961225988577,964674012545), powerIntervalFromScaled (265174422191422639/1000000000000000000:ℚ) (1409363059657,1413591332097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383)⟩,⟨powerIntervalFromScaled (303873076659077361/1000000000000000000:ℚ) (1723277375785,1727916136821), powerIntervalFromScaled (37956967108467577/100000000000000000:ℚ) (2393062957088,2398300458653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (135413375156695153/1000000000000000000:ℚ) (522597188685,524960659518), powerIntervalFromScaled (193308803357817163/1000000000000000000:ℚ) (883835532555,887119782313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15345053120769,15376374926604), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035)⟩,⟨powerIntervalFromScaled (203094392690695153/1000000000000000000:ℚ) (950671078684,954097346340), powerIntervalFromScaled (264688980146717163/1000000000000000000:ℚ) (1405556070474,1409778751228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (315080570426482837/1000000000000000000:ℚ) (1817920038876,1822664573632), powerIntervalFromScaled (392056342351504847/1000000000000000000:ℚ) (2510180230073,2515490299402)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463)⟩,⟨powerIntervalFromScaled (34627680786371881/250000000000000000:ℚ) (540338566784,542754571214), powerIntervalFromScaled (197336069691455717/1000000000000000000:ℚ) (911151321742,914494518183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035), powerIntervalFromScaled (8551354483/6852659200:ℚ) (15920955541988,15956252029167)⟩,⟨powerIntervalFromScaled (50478364418771881/250000000000000000:ℚ) (942522188640,945931536688), powerIntervalFromScaled (264546403795355717/1000000000000000000:ℚ) (1404438573122,1408659609506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299)⟩,⟨powerIntervalFromScaled (326050082741644283/1000000000000000000:ℚ) (1912119105201,1916961425964), powerIntervalFromScaled (101076607984528119/250000000000000000:ℚ) (2626818146010,2632192174951)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982)⟩,⟨powerIntervalFromScaled (4830935276945573/31250000000000000:ℚ) (635443593579,638126651302), powerIntervalFromScaled (93572710601958253/500000000000000000:ℚ) (842554253470,845746951288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (15920955541988,15956252029167), powerIntervalFromScaled (85885342851/68526592000:ℚ) (16066668451116,16102986578404)⟩,⟨powerIntervalFromScaled (6744425494376823/31250000000000000:ℚ) (1039913681395,1043518431632), powerIntervalFromScaled (125051115258308253/500000000000000000:ℚ) (1292727184571,1296776781880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642)⟩,⟨powerIntervalFromScaled (175713084338341747/500000000000000000:ℚ) (2135819860059,2140866538950), powerIntervalFromScaled (12374159512616927/31250000000000000:ℚ) (2547287245330,2552618543958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (156564695105444169/1000000000000000000:ℚ) (647462636141,650177816657), powerIntervalFromScaled (1893777538592279/10000000000000000:ℚ) (857432409648,860658453093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85885342851/68526592000:ℚ) (16066668451116,16102986578404), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480)⟩,⟨powerIntervalFromScaled (215604044562044169/1000000000000000000:ℚ) (1038366497266,1041968256153), powerIntervalFromScaled (2501763875081279/10000000000000000:ℚ) (1293293051711,1297343553648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (3568573629649721/10000000000000000:ℚ) (2184725520488,2189811962643), powerIntervalFromScaled (401792358921055831/1000000000000000000:ℚ) (2602741528194,2608103015199)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (66029185583/51394944000:ℚ) (16924375063699,16966833447315)⟩,⟨powerIntervalFromScaled (79323724749786829/500000000000000000:ℚ) (660217374357,662966269999), powerIntervalFromScaled (47929305045386881/250000000000000000:ℚ) (873114462368,876375225078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480), powerIntervalFromScaled (86628938893/68526592000:ℚ) (16360181149906,16398576370313)⟩,⟨powerIntervalFromScaled (107736578599886829/500000000000000000:ℚ) (1037436094284,1041036052615), powerIntervalFromScaled (62584179698086881/250000000000000000:ℚ) (1294516759019,1298569215948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22541414149183,22628825891851)⟩,⟨powerIntervalFromScaled (90557165368588119/250000000000000000:ℚ) (2233441727536,2238566113421), powerIntervalFromScaled (203775897477013171/500000000000000000:ℚ) (2658003674454,2663393447168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (16924375063699,16966833447315), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842)⟩,⟨powerIntervalFromScaled (160838340212675369/1000000000000000000:ℚ) (673720651873,676504829811), powerIntervalFromScaled (194163952034166117/1000000000000000000:ℚ) (889613308403,892910132969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86628938893/68526592000:ℚ) (16360181149906,16398576370313), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16507981539424,16547432283535)⟩,⟨powerIntervalFromScaled (215429087643375369/1000000000000000000:ℚ) (1037122889702,1040722241618), powerIntervalFromScaled (250583343413466117/1000000000000000000:ℚ) (1296399817433,1300455279274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22541414149183,22628825891851), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (367539956514233883/1000000000000000000:ℚ) (2281953186954,2287113741384), powerIntervalFromScaled (413251291305924631/1000000000000000000:ℚ) (2713058046194,2718474250594)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17176040447346,17220340531078)⟩,⟨powerIntervalFromScaled (6525500561871533/40000000000000000:ℚ) (687985805852,690806806297), powerIntervalFromScaled (98359040031394511/500000000000000000:ℚ) (906942277426,910276473599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16507981539424,16547432283535), powerIntervalFromScaled (17474506987/13705318400:ℚ) (16656478353666,16696995986504)⟩,⟨powerIntervalFromScaled (8618878740167533/40000000000000000:ℚ) (1037427645764,1041027587738), powerIntervalFromScaled (125458189629994511/500000000000000000:ℚ) (1298944054153,1303003569337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (30533641039/20557977600:ℚ) (22949658894152,23040622951853)⟩,⟨powerIntervalFromScaled (186395570753155489/500000000000000000:ℚ) (2330244953572,2335439945478), powerIntervalFromScaled (16755629121228467/40000000000000000:ℚ) (2767889336753,2773330167182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17176040447346,17220340531078), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (165545116462935031/1000000000000000000:ℚ) (703026652256,705885986635), powerIntervalFromScaled (49844933429428881/250000000000000000:ℚ) (925115120002,928487962871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/13705318400:ℚ) (16656478353666,16696995986504), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312)⟩,⟨powerIntervalFromScaled (215601931119335031/1000000000000000000:ℚ) (1038351471881,1041953201699), powerIntervalFromScaled (62833985771428881/250000000000000000:ℚ) (1302151613415,1306216227839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (22949658894152,23040622951853), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (94495527740721119/250000000000000000:ℚ) (2378302419288,2383530161452), powerIntervalFromScaled (424469986407964969/1000000000000000000:ℚ) (2822482559966,2827946258834)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17429652306218,17475826228495)⟩,⟨powerIntervalFromScaled (5251915362679881/31250000000000000:ℚ) (718857471022,721756620121), powerIntervalFromScaled (40429808255145761/200000000000000000:ℚ) (944145995518,947558723672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312), powerIntervalFromScaled (88116130977/68526592000:ℚ) (16955562443372,16998248088794)⟩,⟨powerIntervalFromScaled (3372173524622753/15625000000000000:ℚ) (1039895826408,1043500542144), powerIntervalFromScaled (50368430106325761/200000000000000000:ℚ) (1306024956968,1310095712945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756)⟩,⟨powerIntervalFromScaled (76622552093294239/200000000000000000:ℚ) (2426111301779,2431370150560), powerIntervalFromScaled (1679644331720093/3906250000000000:ℚ) (2876823040048,2882307897516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17429652306218,17475826228495), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605)⟩,⟨powerIntervalFromScaled (170686182327143279/1000000000000000000:ℚ) (735492991200,738433403266), powerIntervalFromScaled (51256532465149129/250000000000000000:ℚ) (964049460090,967503273757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88116130977/68526592000:ℚ) (16955562443372,16998248088794), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17106150309534,17149937148542)⟩,⟨powerIntervalFromScaled (216123620733443279/1000000000000000000:ℚ) (1042062518011,1045671416995), powerIntervalFromScaled (63108779036299129/250000000000000000:ℚ) (1310566864221,1314644799420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (97045746662325871/250000000000000000:ℚ) (2473657633904,2478945988935), powerIntervalFromScaled (435447499229956721/1000000000000000000:ℚ) (2930896402046,2936400755692)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17685211999393,17733292059288)⟩,⟨powerIntervalFromScaled (693679720838829/4000000000000000:ℚ) (752948376095,755931464917), powerIntervalFromScaled (104005562732242059/500000000000000000:ℚ) (984840454504,988336513673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17106150309534,17149937148542), powerIntervalFromScaled (88859727019/68526592000:ℚ) (17257435781832,17302335318910)⟩,⟨powerIntervalFromScaled (866062416990029/4000000000000000:ℚ) (1044853706622,1048467984407), powerIntervalFromScaled (126557476700942059/500000000000000000:ℚ) (1315780432095,1319866578478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951)⟩,⟨powerIntervalFromScaled (196596343586957941/500000000000000000:ℚ) (2520927753726,2526244057598), powerIntervalFromScaled (1763382088626371/4000000000000000:ℚ) (2984688562836,2990210797308)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (223/256:ℚ) (7473721911532,7484043192097)⟩ ![
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17685211999393,17733292059288), powerIntervalFromScaled (9005712999/6852659200:ℚ) (17749406430254,17797968090024)⟩,⟨powerIntervalFromScaled (2855354160796217/15625000000000000:ℚ) (813458075381,816584391305), powerIntervalFromScaled (203136866790286593/1000000000000000000:ℚ) (950964587097,954391462164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88859727019/68526592000:ℚ) (17257435781832,17302335318910), powerIntervalFromScaled (178091252059/137053184000:ℚ) (17333340211751,17378800422853)⟩,⟨powerIntervalFromScaled (7020607281501809/31250000000000000:ℚ) (1103384494860,1107108979917), powerIntervalFromScaled (245914488546386593/1000000000000000000:ℚ) (1260901946937,1264900051063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951), powerIntervalFromScaled (311183277823/205579776000:ℚ) (23882253914041,23981462786605)⟩,⟨powerIntervalFromScaled (406109046890913407/1000000000000000000:ℚ) (2644125279813,2649508115632), powerIntervalFromScaled (13612712605223191/31250000000000000:ℚ) (2932479369355,2937984270616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7473721911532,7484043192097), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (9005712999/6852659200:ℚ) (17749406430254,17797968090024), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (46054336634238027/250000000000000000:ℚ) (823166928811,826315569656), powerIntervalFromScaled (204684709881791609/1000000000000000000:ℚ) (961680546851,965129503775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (178091252059/137053184000:ℚ) (17333340211751,17378800422853), powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029)⟩,⟨powerIntervalFromScaled (56237463384663027/250000000000000000:ℚ) (1105490723687,1109219084352), powerIntervalFromScaled (246291331732091609/1000000000000000000:ℚ) (1263755320611,1267758091234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (23882253914041,23981462786605), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (408600038496908391/1000000000000000000:ℚ) (2668101854737,2673496605167), powerIntervalFromScaled (109557058177036973/250000000000000000:ℚ) (2958567444654,2964081183162)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (225/256:ℚ) (7615857097034,7625693767197)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (135551437111/102789888000:ℚ) (17878160848319,17927691803826)⟩,⟨powerIntervalFromScaled (185719330572583139/1000000000000000000:ℚ) (833093658089,836264943441), powerIntervalFromScaled (206259589809638493/1000000000000000000:ℚ) (972623362654,976094680139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029), powerIntervalFromScaled (178834848101/137053184000:ℚ) (17485672641459,17532262872141)⟩,⟨powerIntervalFromScaled (225262223741083139/1000000000000000000:ℚ) (1107757584818,1111490109799), powerIntervalFromScaled (246689945150338493/1000000000000000000:ℚ) (1266775797090,1270783496747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (312482581697/205579776000:ℚ) (24092140855692,24193229647792)⟩,⟨powerIntervalFromScaled (411075853282261507/1000000000000000000:ℚ) (2692001419360,2697407718147), powerIntervalFromScaled (440834453824016861/1000000000000000000:ℚ) (2984577942597,2990100141829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7615857097034,7625693767197), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (135551437111/102789888000:ℚ) (17878160848319,17927691803826), powerIntervalFromScaled (22630718029/17131648000:ℚ) (17942720877467,17992739533800)⟩,⟨powerIntervalFromScaled (93624317797713573/500000000000000000:ℚ) (843240307539,846434551774), powerIntervalFromScaled (51965380487449679/250000000000000000:ℚ) (983795038541,987288989689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (178834848101/137053184000:ℚ) (17485672641459,17532262872141), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17562100713978,17609260298813)⟩,⟨powerIntervalFromScaled (112798279547063573/500000000000000000:ℚ) (1110185505369,1113922482660), powerIntervalFromScaled (61777585658949679/250000000000000000:ℚ) (1269963860456,1273976750664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (24092140855692,24193229647792), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551)⟩,⟨powerIntervalFromScaled (103384119696875321/250000000000000000:ℚ) (2715822370984,2721239857194), powerIntervalFromScaled (221712726389836427/500000000000000000:ℚ) (3010509209687,3016039498781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (227/256:ℚ) (7759401632652,7768736171802)⟩ ![
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (17942720877467,17992739533800), powerIntervalFromScaled (136017179237/102789888000:ℚ) (18007402814600,18057911210369)⟩,⟨powerIntervalFromScaled (47201319682187421/250000000000000000:ℚ) (853608944825,856826456983), powerIntervalFromScaled (104745260805619869/500000000000000000:ℚ) (995197600138,998714452325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17562100713978,17609260298813), powerIntervalFromScaled (179578444143/137053184000:ℚ) (17638703406645,17686435247597)⟩,⟨powerIntervalFromScaled (56488218751487421/250000000000000000:ℚ) (1112774933974,1116516650786), powerIntervalFromScaled (123776268980069869/500000000000000000:ℚ) (1273320014795,1277338355986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551), powerIntervalFromScaled (104593961857/68526592000:ℚ) (24302989979183,24405976154730)⟩,⟨powerIntervalFromScaled (207990951306730131/500000000000000000:ℚ) (2739563123756,2744991441753), powerIntervalFromScaled (111500303926837579/250000000000000000:ℚ) (3036359608976,3041897622709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7759401632652,7768736171802), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (136017179237/102789888000:ℚ) (18007402814600,18057911210369), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898)⟩,⟨powerIntervalFromScaled (47597319255683347/250000000000000000:ℚ) (864201660524,867442744186), powerIntervalFromScaled (211146604037288853/1000000000000000000:ℚ) (1006833094292,1010373109047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179578444143/137053184000:ℚ) (17638703406645,17686435247597), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17715480755654,17763787758969)⟩,⟨powerIntervalFromScaled (56582796703908347/250000000000000000:ℚ) (1115526340756,1119273083450), powerIntervalFromScaled (248016544832788853/1000000000000000000:ℚ) (1276844784160,1280868835611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (24302989979183,24405976154730), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (418412112421011147/1000000000000000000:ℚ) (2763222108438,2768660907859), powerIntervalFromScaled (112140432201491653/250000000000000000:ℚ) (3062127519845,3067672898609)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (229/256:ℚ) (7904356891013,7913171638187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898), powerIntervalFromScaled (2676135713/2015488000:ℚ) (18137132496355,18188626496716)⟩,⟨powerIntervalFromScaled (96000323727520909/500000000000000000:ℚ) (875020567709,878285520866), powerIntervalFromScaled (212829784405809803/1000000000000000000:ℚ) (1018703588697,1022267021578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17715480755654,17763787758969), powerIntervalFromScaled (36064408037/27410636800:ℚ) (17792432797134,17841317873331)⟩,⟨powerIntervalFromScaled (113365754896770909/500000000000000000:ℚ) (1118440217293,1122192271314), powerIntervalFromScaled (248502376901309803/1000000000000000000:ℚ) (1280538712519,1284568732286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (63016237889/41115955200:ℚ) (24514801683844,24619702754665)⟩,⟨powerIntervalFromScaled (420827095929990197/1000000000000000000:ℚ) (2786797772174,2792246707907), powerIntervalFromScaled (225553489169929091/500000000000000000:ℚ) (3087811337782,3093363727557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7904356891013,7913171638187), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (2676135713/2015488000:ℚ) (18137132496355,18188626496716), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18202180282664,18254170153117)⟩,⟨powerIntervalFromScaled (193639406930944997/1000000000000000000:ℚ) (886067801526,889356916456), powerIntervalFromScaled (107270038914776927/500000000000000000:ℚ) (1030811171524,1034398271998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36064408037/27410636800:ℚ) (17792432797134,17841317873331), powerIntervalFromScaled (90346919103/68526592000:ℚ) (17869559567143,17919025631009)⟩,⟨powerIntervalFromScaled (227153859141744997/1000000000000000000:ℚ) (1121517076574,1125274726382), powerIntervalFromScaled (124505023875826927/500000000000000000:ℚ) (1284402363701,1288438608548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (24514801683844,24619702754665), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819)⟩,⟨powerIntervalFromScaled (211613420459673073/500000000000000000:ℚ) (2810288578277,2815747310430), powerIntervalFromScaled (453636950639255003/1000000000000000000:ℚ) (3113409474175,3118968526506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (231/256:ℚ) (8050724234022,8059001388893)⟩ ![
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18202180282664,18254170153117), powerIntervalFromScaled (136948663489/102789888000:ℚ) (18267350060330,18319837849359)⟩,⟨powerIntervalFromScaled (6103299133902669/31250000000000000:ℚ) (897345518793,900659081927), powerIntervalFromScaled (216277499357674717/1000000000000000000:ℚ) (1043157951065,1046768962383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (17869559567143,17919025631009), powerIntervalFromScaled (181065636227/137053184000:ℚ) (17946861101676,17996911072257)⟩,⟨powerIntervalFromScaled (7112445312346419/31250000000000000:ℚ) (1124757452958,1128520981959), powerIntervalFromScaled (249539570909774717/1000000000000000000:ℚ) (1288436321341,1292479046675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819), powerIntervalFromScaled (316380493319/205579776000:ℚ) (24727576367519,24834409893195)⟩,⟨powerIntervalFromScaled (425611335225625283/1000000000000000000:ℚ) (2833693005997,2839161199881), powerIntervalFromScaled (14254738503084831/31250000000000000:ℚ) (3138920356104,3144485728074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8050724234022,8059001388893), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (136948663489/102789888000:ℚ) (18267350060330,18319837849359), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665)⟩,⟨powerIntervalFromScaled (98499580139963459/500000000000000000:ℚ) (908855897576,912194189376), powerIntervalFromScaled (218042063975090241/1000000000000000000:ℚ) (1055746055364,1059381214437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181065636227/137053184000:ℚ) (17946861101676,17996911072257), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254)⟩,⟨powerIntervalFromScaled (114032348710513459/500000000000000000:ℚ) (1128161902110,1131931592590), powerIntervalFromScaled (250090959840490241/1000000000000000000:ℚ) (1292641188813,1296690648611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (24727576367519,24834409893195), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (427980566743809759/1000000000000000000:ℚ) (2857009550334,2862486876429), powerIntervalFromScaled (229325504588686541/500000000000000000:ℚ) (3164342426144,3169913780345)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665), powerIntervalFromScaled (27482881123/20557977600:ℚ) (18398055672756,18451545454223)⟩,⟨powerIntervalFromScaled (198720187609446313/1000000000000000000:ℚ) (920601136803,923964431628), powerIntervalFromScaled (21983378660374841/100000000000000000:ℚ) (1068577631865,1072237169141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254), powerIntervalFromScaled (181809232269/137053184000:ℚ) (18101988607950,18153215166107)⟩,⟨powerIntervalFromScaled (228553216421046313/1000000000000000000:ℚ) (1131731000957,1135507134008), powerIntervalFromScaled (25066422794964841/100000000000000000:ℚ) (1297017589168,1301074035913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (105893265731/68526592000:ℚ) (24941314426580,25050098014290)⟩,⟨powerIntervalFromScaled (43033452342555159/100000000000000000:ℚ) (2880236721813,2885722855750), powerIntervalFromScaled (461135068397253687/1000000000000000000:ℚ) (3189674142158,3195251146671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8198505013039,8206226636890), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (27482881123/20557977600:ℚ) (18398055672756,18451545454223), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18463591548948,18517585409187)⟩,⟨powerIntervalFromScaled (200468670896694991/1000000000000000000:ℚ) (932583455848,935972021829), powerIntervalFromScaled (221652682102927343/1000000000000000000:ℚ) (1081654847056,1085338986397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181809232269/137053184000:ℚ) (18101988607950,18153215166107), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18179814651346,18231633898850)⟩,⟨powerIntervalFromScaled (229063821930394991/1000000000000000000:ℚ) (1135465347611,1139248203069), powerIntervalFromScaled (251259388583527343/1000000000000000000:ℚ) (1301566165060,1305629849667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (24941314426580,25050098014290), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595)⟩,⟨powerIntervalFromScaled (432673193279472657/1000000000000000000:ℚ) (2903373046297,2908867668827), powerIntervalFromScaled (463603796344105009/1000000000000000000:ℚ) (3214913977125,3220496305487)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733)⟩ ![
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18463591548948,18517585409187), powerIntervalFromScaled (45960049247/34263296000:ℚ) (18529249499360,18583749496675)⟩,⟨powerIntervalFromScaled (50561156674031663/250000000000000000:ℚ) (944805094150,948219193058), powerIntervalFromScaled (223498765269724677/1000000000000000000:ℚ) (1094979886121,1098688844679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18179814651346,18231633898850), powerIntervalFromScaled (182552828311/137053184000:ℚ) (18257815602575,18310230475442)⟩,⟨powerIntervalFromScaled (57399132204856663/250000000000000000:ℚ) (1139365561313,1143155417684), powerIntervalFromScaled (251876455029924677/1000000000000000000:ℚ) (1306287578670,1310358750422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595), powerIntervalFromScaled (318979101067/205579776000:ℚ) (25156016255934,25266767560295)⟩,⟨powerIntervalFromScaled (434996564369975323/1000000000000000000:ℚ) (2926417064788,2931919861755), powerIntervalFromScaled (116514294916468337/250000000000000000:ℚ) (3240060418940,3245647750122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8347700569048,8354848585733), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (45960049247/34263296000:ℚ) (18529249499360,18583749496675), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770)⟩,⟨powerIntervalFromScaled (25506008936746739/125000000000000000:ℚ) (957268310820,960708197935), powerIntervalFromScaled (112686025419897937/500000000000000000:ℚ) (1108554952598,1112288940687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (182552828311/137053184000:ℚ) (18257815602575,18310230475442), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18335991497298,18389004935772)⟩,⟨powerIntervalFromScaled (28768918986721739/125000000000000000:ℚ) (1143432282353,1147229416744), powerIntervalFromScaled (126257720259147937/500000000000000000:ℚ) (1311182511632,1315261418105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (25156016255934,25266767560295), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (218652312408802063/500000000000000000:ℚ) (2949367333241,2954877995561), powerIntervalFromScaled (58561900634053261/125000000000000000:ℚ) (3265111970240,3270703988616)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770), powerIntervalFromScaled (138345889867/102789888000:ℚ) (18660931705361,18716450161520)⟩,⟨powerIntervalFromScaled (205879021708473841/1000000000000000000:ℚ) (969975384258,973441308240), powerIntervalFromScaled (45454510697526167/200000000000000000:ℚ) (1122382268036,1126141489009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18335991497298,18389004935772), powerIntervalFromScaled (10782142609/8061952000:ℚ) (18414342371114,18467957319655)⟩,⟨powerIntervalFromScaled (230728305894973841/1000000000000000000:ℚ) (1147666171995,1151470860043), powerIntervalFromScaled (50635271644146167/200000000000000000:ℚ) (1316251664945,1320338551942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (18839906173/12092928000:ℚ) (25371682249039,25484418971953)⟩,⟨powerIntervalFromScaled (87919472559553833/200000000000000000:ℚ) (2972222422380,2977740646006), powerIntervalFromScaled (470917859334826159/1000000000000000000:ℚ) (3290067148224,3295663543547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8498312232832,8504868429715), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (138345889867/102789888000:ℚ) (18660931705361,18716450161520), powerIntervalFromScaled (4619292031/3426329600:ℚ) (18726956002129,18782986784940)⟩,⟨powerIntervalFromScaled (202868646181867/976562500000000:ℚ) (982928611768,986420814528), powerIntervalFromScaled (114600143913439719/500000000000000000:ℚ) (1136464071656,1140248721783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8061952000:ℚ) (18414342371114,18467957319655), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18492868259555,18547087666836)⟩,⟨powerIntervalFromScaled (903622677736843/3906250000000000:ℚ) (1152067912387,1155880428193), powerIntervalFromScaled (126929610625789719/500000000000000000:ℚ) (1321495758885,1325590870363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (25371682249039,25484418971953), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696)⟩,⟨powerIntervalFromScaled (220937383270460281/500000000000000000:ℚ) (2994980917520,3000506403421), powerIntervalFromScaled (3697852572541939/7812500000000000:ℚ) (3314924484488,3320524951860)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013)⟩ ![
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (18726956002129,18782986784940), powerIntervalFromScaled (138811631993/102789888000:ℚ) (18793102455477,18849647633011)⟩,⟨powerIntervalFromScaled (209623503723223633/1000000000000000000:ℚ) (996130309195,999649025760), powerIntervalFromScaled (231155268411791997/1000000000000000000:ℚ) (1150802620030,1154612888368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18492868259555,18547087666836), powerIntervalFromScaled (36808004079/27410636800:ℚ) (18571569198088,18626396016985)⟩,⟨powerIntervalFromScaled (231948665325823633/1000000000000000000:ℚ) (1156638206484,1160458822538), powerIntervalFromScaled (254564042669191997/1000000000000000000:ℚ) (1326915532923,1331019110924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696), powerIntervalFromScaled (21438513921/13705318400:ℚ) (25588312797913,25703052688407)⟩,⟨powerIntervalFromScaled (444136824331308003/1000000000000000000:ℚ) (3017641418387,3023173872518), powerIntervalFromScaled (475717001816376367/1000000000000000000:ℚ) (3339682524851,3345286764695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8650341325127,8656287354013), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (138811631993/102789888000:ℚ) (18793102455477,18849647633011), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (211537068025646663/1000000000000000000:ℚ) (1009582810554,1013128268939), powerIntervalFromScaled (233137509736255417/1000000000000000000:ℚ) (1165400186737,1169236255009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36808004079/27410636800:ℚ) (18571569198088,18626396016985), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704)⟩,⟨powerIntervalFromScaled (232592099922846663/1000000000000000000:ℚ) (1161377777947,1165206765060), powerIntervalFromScaled (255290835475155417/1000000000000000000:ℚ) (1332511745618,1336624030199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (25588312797913,25703052688407), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (446383524507344583/1000000000000000000:ℚ) (3040202538954,3045741672229), powerIntervalFromScaled (478093463880053337/1000000000000000000:ℚ) (3364339829193,3369947547227)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (46425791373/34263296000:ℚ) (18925761913929,18983342094847)⟩,⟨powerIntervalFromScaled (21347820274944531/100000000000000000:ℚ) (1023288467663,1026860888739), powerIntervalFromScaled (235147026235559191/1000000000000000000:ℚ) (1180259062058,1184121104522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704), powerIntervalFromScaled (184783616437/137053184000:ℚ) (18729496366980,18785546884522)⟩,⟨powerIntervalFromScaled (23325772378194531/100000000000000000:ℚ) (1166287371048,1170124998278), powerIntervalFromScaled (256039612615559191/1000000000000000000:ℚ) (1338285174530,1342406403690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (322877012689/205579776000:ℚ) (25805908293145,25922669147221)⟩,⟨powerIntervalFromScaled (448614855460540809/1000000000000000000:ℚ) (3062662907275,3068208435538), powerIntervalFromScaled (48045450248795469/100000000000000000:ℚ) (3388894971302,3394505878508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8803789156788,8809106534839), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (46425791373/34263296000:ℚ) (18925761913929,18983342094847), powerIntervalFromScaled (69755122591/51394944000:ℚ) (18992274959965,19050375754401)⟩,⟨powerIntervalFromScaled (53861730995431493/250000000000000000:ℚ) (1037249649792,1040849247154), powerIntervalFromScaled (237183832286282631/1000000000000000000:ℚ) (1195381552645,1199269735976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (184783616437/137053184000:ℚ) (18729496366980,18785546884522), powerIntervalFromScaled (92577707229/68526592000:ℚ) (18808722667951,18865389480899)⟩,⟨powerIntervalFromScaled (58486387832981493/250000000000000000:ℚ) (1171367750570,1175214285153), powerIntervalFromScaled (256810386981182631/1000000000000000000:ℚ) (1344236616112,1348367025723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (25805908293145,25922669147221), powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322)⟩,⟨powerIntervalFromScaled (450830805635317369/1000000000000000000:ℚ) (3085021165320,3090572809317), powerIntervalFromScaled (120700026177593507/250000000000000000:ℚ) (3413346538710,3418960351308)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579)⟩ ![
    ⟨⟨powerIntervalFromScaled (69755122591/51394944000:ℚ) (18992274959965,19050375754401), powerIntervalFromScaled (27948623249/20557977600:ℚ) (19058910244442,19117533730182)⟩,⟨powerIntervalFromScaled (10872162387244767/50000000000000000:ℚ) (1051468743313,1055095723146), powerIntervalFromScaled (239247942206684251/1000000000000000000:ℚ) (1210769981214,1214684464372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (18808722667951,18865389480899), powerIntervalFromScaled (185527212479/137053184000:ℚ) (18888124160243,18945410238221)⟩,⟨powerIntervalFromScaled (11732779847049767/50000000000000000:ℚ) (1176619701703,1180475408980), powerIntervalFromScaled (257603171408084251/1000000000000000000:ℚ) (1350366885609,1354506709343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26024469123905,26143268784388)⟩,⟨powerIntervalFromScaled (453031363528415749/1000000000000000000:ℚ) (3107275968818,3112833454171), powerIntervalFromScaled (24256512883785233/50000000000000000:ℚ) (3437693132547,3443309571963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8958657028945,8963327139579), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (27948623249/20557977600:ℚ) (19058910244442,19117533730182), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19125667787751,19184816044997)⟩,⟨powerIntervalFromScaled (43893437999479741/200000000000000000:ℚ) (1065948151351,1069602712301), powerIntervalFromScaled (120669685128870037/500000000000000000:ℚ) (1226426686237,1230367620344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185527212479/137053184000:ℚ) (18888124160243,18945410238221), powerIntervalFromScaled (371798021/274106368:ℚ) (18967700879001,19025609195807)⟩,⟨powerIntervalFromScaled (47077574983279741/200000000000000000:ℚ) (1182044029926,1185909173274), powerIntervalFromScaled (129208989338820037/500000000000000000:ℚ) (1356676816944,1360826286204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26024469123905,26143268784388), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (227608258844279963/500000000000000000:ℚ) (3129425987108,3134989044282), powerIntervalFromScaled (97488989714060259/200000000000000000:ℚ) (3461933367393,3467552160233)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19125667787751,19184816044997), powerIntervalFromScaled (140208858371/102789888000:ℚ) (19192547610250,19252222721624)⟩,⟨powerIntervalFromScaled (22151876663382211/100000000000000000:ℚ) (1080690293443,1084372626486), powerIntervalFromScaled (60864532660673677/250000000000000000:ℚ) (1242354021634,1246321549847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (18967700879001,19025609195807), powerIntervalFromScaled (186270808521/137053184000:ℚ) (19047452859311,19105986392905)⟩,⟨powerIntervalFromScaled (23614239950572211/100000000000000000:ℚ) (1187641560904,1191516401657), powerIntervalFromScaled (64813705379423677/250000000000000000:ℚ) (1363167262615,1367326606459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26243995677959,26364852034339)⟩,⟨powerIntervalFromScaled (114346564179051323/250000000000000000:ℚ) (3151469902987,3157038267263), powerIntervalFromScaled (48974416463767789/100000000000000000:ℚ) (3486065871131,3491686749151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9114946233150,9118950326932), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (140208858371/102789888000:ℚ) (19192547610250,19252222721624), powerIntervalFromScaled (4130639101/3023232000:ℚ) (19259549732265,19319753782802)⟩,⟨powerIntervalFromScaled (4471959869717847/20000000000000000:ℚ) (1095697605213,1099407893518), powerIntervalFromScaled (245604237508325191/1000000000000000000:ℚ) (1258554356475,1262548613864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186270808521/137053184000:ℚ) (19047452859311,19105986392905), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19127380136192,19186541868691)⟩,⟨powerIntervalFromScaled (4738383697939847/20000000000000000:ℚ) (1193413140362,1197297937744), powerIntervalFromScaled (260113712602225191/1000000000000000000:ℚ) (1369839093575,1374008538646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26243995677959,26364852034339), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447)⟩,⟨powerIntervalFromScaled (459540569262574809/1000000000000000000:ℚ) (3173406412557,3178979824005), powerIntervalFromScaled (9840557863572153/20000000000000000:ℚ) (3510089284814,3515711984890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044)⟩ ![
    ⟨⟨powerIntervalFromScaled (4130639101/3023232000:ℚ) (19259549732265,19319753782802), powerIntervalFromScaled (46891533499/34263296000:ℚ) (19326674174095,19387409251240)⟩,⟨powerIntervalFromScaled (1128524431614651/5000000000000000:ℚ) (1110972538037,1114710956839), powerIntervalFromScaled (61944426236351209/250000000000000000:ℚ) (1275030074692,1279051188109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19127380136192,19186541868691), powerIntervalFromScaled (187014404563/137053184000:ℚ) (19207482744602,19267275662276)⟩,⟨powerIntervalFromScaled (1188591226096651/5000000000000000:ℚ) (1199359633966,1203254645017), powerIntervalFromScaled (65248666138176209/250000000000000000:ℚ) (1376693199117,1380872969571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26464488341674,26587419329963)⟩,⟨powerIntervalFromScaled (115419861007398791/250000000000000000:ℚ) (3195234225094,3200812428541), powerIntervalFromScaled (2471480607746849/5000000000000000:ℚ) (3534002262515,3539626526611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9272658051531,9275977247044), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (46891533499/34263296000:ℚ) (19326674174095,19387409251240), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613)⟩,⟨powerIntervalFromScaled (227839460851799339/1000000000000000000:ℚ) (1126517558723,1130284275185), powerIntervalFromScaled (249978546988428769/1000000000000000000:ℚ) (1291783574782,1295831662738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187014404563/137053184000:ℚ) (19207482744602,19267275662276), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696)⟩,⟨powerIntervalFromScaled (238539594543499339/1000000000000000000:ℚ) (1205481927199,1209387406700), powerIntervalFromScaled (261897689937728769/1000000000000000000:ℚ) (1383730486754,1387920804187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26464488341674,26587419329963), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (463802869769471231/1000000000000000000:ℚ) (3216952062900,3222534807903), powerIntervalFromScaled (496548837162800661/1000000000000000000:ℚ) (3557803471203,3563429046348)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613), powerIntervalFromScaled (141140342623/102789888000:ℚ) (19461290098238,19523093500561)⟩,⟨powerIntervalFromScaled (230001732718021271/1000000000000000000:ℚ) (1142335149192,1146130322281), powerIntervalFromScaled (63051694404113059/250000000000000000:ℚ) (1308817269524,1312892442063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696), powerIntervalFromScaled (37551600121/27410636800:ℚ) (19368214095531,19429278358924)⟩,⟨powerIntervalFromScaled (239383246881721271/1000000000000000000:ℚ) (1211780925227,1215697125628), powerIntervalFromScaled (65705700318338059/250000000000000000:ℚ) (1390951882089,1395152965463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (65614845637/41115955200:ℚ) (26685947500033,26810971102610)⟩,⟨powerIntervalFromScaled (116477708821111941/250000000000000000:ℚ) (3238558661175,3244145701988), powerIntervalFromScaled (498786027486878729/1000000000000000000:ℚ) (3581491590613,3587118228863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9431793756931,9434409041644), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (141140342623/102789888000:ℚ) (19461290098238,19523093500561), powerIntervalFromScaled (23562202281/17131648000:ℚ) (19528781620994,19591122326693)⟩,⟨powerIntervalFromScaled (232191717506051939/1000000000000000000:ℚ) (1158427806176,1162251586521), powerIntervalFromScaled (254462410754018293/1000000000000000000:ℚ) (1326133585703,1330235944277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37551600121/27410636800:ℚ) (19368214095531,19429278358924), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19448842907654,19510547339859)⟩,⟨powerIntervalFromScaled (240249216189451939/1000000000000000000:ℚ) (1218257552778,1222184724121), powerIntervalFromScaled (263770011024718293/1000000000000000000:ℚ) (1398358328706,1402570394278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (26685947500033,26810971102610), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197)⟩,⟨powerIntervalFromScaled (468003329425481707/1000000000000000000:ℚ) (3260052767873,3265643863420), powerIntervalFromScaled (501007680044348061/1000000000000000000:ℚ) (3605065313108,3610692771522)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170)⟩ ![
    ⟨⟨powerIntervalFromScaled (23562202281/17131648000:ℚ) (19528781620994,19591122326693), powerIntervalFromScaled (141606084749/102789888000:ℚ) (19596395544452,19659275650584)⟩,⟨powerIntervalFromScaled (117204715369847247/500000000000000000:ℚ) (1174798040904,1178650570670), powerIntervalFromScaled (25674546027080673/100000000000000000:ℚ) (1343734963833,1347864601175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19448842907654,19510547339859), powerIntervalFromScaled (188501596647/137053184000:ℚ) (19529647190514,19591994794335)⟩,⟨powerIntervalFromScaled (120568758182297247/500000000000000000:ℚ) (1224912753993,1228851143843), powerIntervalFromScaled (26473933160480673/100000000000000000:ℚ) (1405950788022,1410174049268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197), powerIntervalFromScaled (109791177353/68526592000:ℚ) (26908373536642,27035507782107)⟩,⟨powerIntervalFromScaled (47008034109319327/100000000000000000:ℚ) (3281433143588,3287028057431), powerIntervalFromScaled (251606891206302753/500000000000000000:ℚ) (3628523343564,3634151384172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9592354613058,9594246844170), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (141606084749/102789888000:ℚ) (19596395544452,19659275650584), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19664131888760,19727553494774)⟩,⟨powerIntervalFromScaled (118327443941268801/500000000000000000:ℚ) (1191448378807,1195329791562), powerIntervalFromScaled (8095498124451531/31250000000000000:ℚ) (1361623857885,1365780857884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188501596647/137053184000:ℚ) (19529647190514,19591994794335), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19610626978759,19673620761117)⟩,⟨powerIntervalFromScaled (121024080624118801/500000000000000000:ℚ) (1231747492292,1235697345659), powerIntervalFromScaled (8304086730507781/31250000000000000:ℚ) (1413730239172,1417964906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (26908373536642,27035507782107), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (14754433101142219/31250000000000000:ℚ) (3302698561417,3308297061727), powerIntervalFromScaled (252702161111631199/500000000000000000:ℚ) (3651864399250,3657492789019)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19664131888760,19727553494774), powerIntervalFromScaled (378858205/274106368:ℚ) (19731990674035,19795955881772)⟩,⟨powerIntervalFromScaled (47785620867714073/200000000000000000:ℚ) (1208381359225,1212291779806), powerIntervalFromScaled (261393863650753717/1000000000000000000:ℚ) (1379802735022,1383987172599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19610626978759,19673620761117), powerIntervalFromScaled (189245192689/137053184000:ℚ) (19691782306975,19755425278900)⟩,⟨powerIntervalFromScaled (48596232925154073/200000000000000000:ℚ) (1238762750240,1242724309502), powerIntervalFromScaled (266744354650853717/1000000000000000000:ℚ) (1421697678869,1425943960406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27131766833745,27261029796769)⟩,⟨powerIntervalFromScaled (474187872852746283/1000000000000000000:ℚ) (3323847806838,3329449666366), powerIntervalFromScaled (101515857432225927/200000000000000000:ℚ) (3675087209696,3680715720504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9754341874612,9755491779893), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (378858205/274106368:ℚ) (19731990674035,19795955881772), powerIntervalFromScaled (71152348969/51394944000:ℚ) (19799971920364,19864482834054)⟩,⟨powerIntervalFromScaled (60307273863180157/250000000000000000:ℚ) (1225599535121,1229539079505), powerIntervalFromScaled (5275184899691667/20000000000000000:ℚ) (1398274075346,1402486016326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189245192689/137053184000:ℚ) (19691782306975,19755425278900), powerIntervalFromScaled (1115394063/806195200:ℚ) (19773113209686,19837408386314)⟩,⟨powerIntervalFromScaled (60984135056680157/250000000000000000:ℚ) (1245959529391,1249933034225), powerIntervalFromScaled (5355601633811667/20000000000000000:ℚ) (1429854121272,1434112221496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27131766833745,27261029796769), powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226)⟩,⟨powerIntervalFromScaled (9524367419728333/20000000000000000:ℚ) (3344879677592,3350484673636), powerIntervalFromScaled (127434666241119843/250000000000000000:ℚ) (3698190516591,3703818925194)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047)⟩ ![
    ⟨⟨powerIntervalFromScaled (71152348969/51394944000:ℚ) (19799971920364,19864482834054), powerIntervalFromScaled (142537569001/102789888000:ℚ) (19868075647806,19933134374064)⟩,⟨powerIntervalFromScaled (60889469127716937/250000000000000000:ℚ) (1243105472796,1247074247963), powerIntervalFromScaled (266152097639754143/1000000000000000000:ℚ) (1417040371630,1421279872620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (19773113209686,19837408386314), powerIntervalFromScaled (189988788731/137053184000:ℚ) (19854619721356,19919570121919)⟩,⟨powerIntervalFromScaled (61228575431341937/250000000000000000:ℚ) (1253338850150,1257324537451), powerIntervalFromScaled (268837968707554143/1000000000000000000:ℚ) (1438200597845,1442470718376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27356127772228,27487537573411)⟩,⟨powerIntervalFromScaled (478233342729945857/1000000000000000000:ℚ) (3365792983567,3371400897942), powerIntervalFromScaled (127970610855958063/250000000000000000:ℚ) (3721173073657,3726801161659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917756787432,9918144966047), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (142537569001/102789888000:ℚ) (19868075647806,19933134374064), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (30739307842602401/125000000000000000:ℚ) (1260901751614,1264899855420), powerIntervalFromScaled (134286217609812769/500000000000000000:ℚ) (1436104129077,1440371237338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (19854619721356,19919570121919), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (30739307842602401/125000000000000000:ℚ) (1260901751614,1264899855420), powerIntervalFromScaled (134959013932312769/500000000000000000:ℚ) (1446738157224,1451020496530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27356127772228,27487537573411), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (240116388611287231/500000000000000000:ℚ) (3386586546679,3392197165688), powerIntervalFromScaled (64251326297835099/125000000000000000:ℚ) (3744033646553,3749661200375)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T9Pack4Fast.wy smallRowParametersB0T9Pack4Fast.wz smallRowParametersB0T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8073298273129/8000000000000:ℚ),(7772098273129/8000000000000:ℚ),(-303057/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527)⟩,⟨powerIntervalFromScaled (199341592672635241/250000000000000000:ℚ) (7158604200326,7162263455338), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467)⟩,⟨powerIntervalFromScaled (186483470024135241/250000000000000000:ℚ) (6487560847075,6491853900617), powerIntervalFromScaled (455970881795099861/500000000000000000:ℚ) (8727780633741,8729596483575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212)⟩,⟨powerIntervalFromScaled (172833650580510241/250000000000000000:ℚ) (5798950306630,5803783225124), powerIntervalFromScaled (438998268157149861/500000000000000000:ℚ) (8252482525578,8254906154272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527), powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434)⟩,⟨powerIntervalFromScaled (888204600935432831/1000000000000000000:ℚ) (8394511110848,8396757395960), powerIntervalFromScaled (482184311228830749/500000000000000000:ℚ) (9478503439028,9479279584381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1436911958835,1450184908376)⟩,⟨powerIntervalFromScaled (838905773341232831/1000000000000000000:ℚ) (7715891777010,7718951172668), powerIntervalFromScaled (456637787543130749/500000000000000000:ℚ) (8746631214978,8748422130584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936)⟩,⟨powerIntervalFromScaled (772207969085232831/1000000000000000000:ℚ) (6827699710246,6831684103614), powerIntervalFromScaled (429459076737780749/500000000000000000:ℚ) (7989144002439,7991886522584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (900217544589367579/1000000000000000000:ℚ) (8562649636776,8564681237942), powerIntervalFromScaled (243130408061337333/250000000000000000:ℚ) (9597033661426,9597637159896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1436911958835,1450184908376), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (855564221517367579/1000000000000000000:ℚ) (7943135205486,7945932092238), powerIntervalFromScaled (230871643888287333/250000000000000000:ℚ) (8891375693719,8892973094601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2101568700073,2117162950936), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991)⟩,⟨powerIntervalFromScaled (775494648107367579/1000000000000000000:ℚ) (6870641424984,6874584983344), powerIntervalFromScaled (214255225357337333/250000000000000000:ℚ) (7963107218343,7965880554877)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (448909025364435161/500000000000000000:ℚ) (8528979342683,8531054341893), powerIntervalFromScaled (966527342968269033/1000000000000000000:ℚ) (9509841118361,9510571837257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349)⟩,⟨powerIntervalFromScaled (430187261384835161/500000000000000000:ℚ) (8009148959453,8011867714262), powerIntervalFromScaled (922063161987969033/1000000000000000000:ℚ) (8871152375241,8872777031047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219)⟩,⟨powerIntervalFromScaled (382824398891335161/500000000000000000:ℚ) (6742261726146,6746326136528), powerIntervalFromScaled (842202799453169033/1000000000000000000:ℚ) (7760698548577,7763706983522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (881139590319333071/1000000000000000000:ℚ) (8296129669288,8298499192404), powerIntervalFromScaled (189316086278851027/200000000000000000:ℚ) (9221550759850,9222693365046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098)⟩,⟨powerIntervalFromScaled (853515568046633071/1000000000000000000:ℚ) (7915074249098,7917904094632), powerIntervalFromScaled (181851569928171027/200000000000000000:ℚ) (8689889018751,8691754800759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947)⟩,⟨powerIntervalFromScaled (742838977261733071/1000000000000000000:ℚ) (6447865374085,6452192701135), powerIntervalFromScaled (162940795371151027/200000000000000000:ℚ) (7389563847792,7392982256479)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (458118484729762769/500000000000000000:ℚ) (8788531077383,8790266348819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (444338437857212769/500000000000000000:ℚ) (8401100945463,8403338912644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (389059586802962769/500000000000000000:ℚ) (6904994156701,6908904752401)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587)⟩,⟨powerIntervalFromScaled (6812811220413/10000000000000:ℚ) (5674896597659,5679813900037), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539)⟩,⟨powerIntervalFromScaled (7197737531461/10000000000000:ℚ) (6154518817853,6159087695724), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373)⟩,⟨powerIntervalFromScaled (5321623814627/10000000000000:ℚ) (3940841921310,3946456183243), powerIntervalFromScaled (169665931617546177/250000000000000000:ℚ) (5642741809843,5647680312051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (108938398489868973/200000000000000000:ℚ) (4078576432195,4084172407340), powerIntervalFromScaled (372174623462464839/500000000000000000:ℚ) (6467226396171,6471537053192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539), powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917)⟩,⟨powerIntervalFromScaled (126554632650888973/200000000000000000:ℚ) (5088669756832,5093928160157), powerIntervalFromScaled (391434388547664839/500000000000000000:ℚ) (6967302613350,6971152756672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373), powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612)⟩,⟨powerIntervalFromScaled (79740187056988973/200000000000000000:ℚ) (2573233995825,2578579646888), powerIntervalFromScaled (297493678527264839/500000000000000000:ℚ) (4646548446196,4651996363744)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829)⟩,⟨powerIntervalFromScaled (104383599070112667/250000000000000000:ℚ) (2754669649765,2760104696165), powerIntervalFromScaled (675904870166167169/1000000000000000000:ℚ) (5608913042726,5613873546212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268)⟩,⟨powerIntervalFromScaled (141623587084137667/250000000000000000:ℚ) (4321849783765,4327396233283), powerIntervalFromScaled (764155710003567169/1000000000000000000:ℚ) (6722861714969,6726944064819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708)⟩,⟨powerIntervalFromScaled (70138650473137667/250000000000000000:ℚ) (1531681751092,1536081530278), powerIntervalFromScaled (529499452940167169/1000000000000000000:ℚ) (3911766329622,3917383519698)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829), powerIntervalFromScaled (159992501/171316480:ℚ) (8656334358238,8662256074265)⟩,⟨powerIntervalFromScaled (201913462383400139/500000000000000000:ℚ) (2622220514252,2627592174376), powerIntervalFromScaled (11133970197477597/20000000000000000:ℚ) (4211984395045,4217555875770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265)⟩,⟨powerIntervalFromScaled (293756981233400139/500000000000000000:ℚ) (4560651164787,4566128625095), powerIntervalFromScaled (14122171279825597/20000000000000000:ℚ) (5982814208452,5987514625954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964390980136,9964559443858)⟩,⟨powerIntervalFromScaled (136798293903750139/500000000000000000:ℚ) (1475938093295,1480261642627), powerIntervalFromScaled (8383640698005597/20000000000000000:ℚ) (2770731264256,2776173325490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8656334358238,8662256074265), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (357126484077430453/1000000000000000000:ℚ) (2187158118526,2192246494485), powerIntervalFromScaled (131274889433239759/250000000000000000:ℚ) (3863877879505,3869499170994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (578425257446530453/1000000000000000000:ℚ) (4456887302808,4462397148727), powerIntervalFromScaled (177358664646489759/250000000000000000:ℚ) (6024462523723,6029131718686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964390980136,9964559443858), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (234714076059730453/1000000000000000000:ℚ) (1177052588345,1180909050069), powerIntervalFromScaled (98573473885789759/250000000000000000:ℚ) (2531357079479,2536679366299)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275)⟩,⟨powerIntervalFromScaled (78394632262642689/250000000000000000:ℚ) (1805141422981,1809872125481), powerIntervalFromScaled (62131400464766869/125000000000000000:ℚ) (3563118280514,3568744115109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461)⟩,⟨powerIntervalFromScaled (143940525407992689/250000000000000000:ℚ) (4426628854712,4432147453009), powerIntervalFromScaled (89904688093629369/125000000000000000:ℚ) (6147751299389,6152325501616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532)⟩,⟨powerIntervalFromScaled (50200279431217689/250000000000000000:ℚ) (934867356371,938260712327), powerIntervalFromScaled (46866584685679369/125000000000000000:ℚ) (2350032720143,2355241378905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (136713684857724981/500000000000000000:ℚ) (1474590736267,1478912403666), powerIntervalFromScaled (236500844625189663/500000000000000000:ℚ) (3311581151926,3317181088240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249)⟩,⟨powerIntervalFromScaled (289825995424524981/500000000000000000:ℚ) (4470847648003,4476353349862), powerIntervalFromScaled (367807827740089663/500000000000000000:ℚ) (6355524864525,6359930471237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719)⟩,⟨powerIntervalFromScaled (85997174551024981/500000000000000000:ℚ) (743829350233,746790222191), powerIntervalFromScaled (180412177034639663/500000000000000000:ℚ) (2220671605056,2225786203329)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405)⟩,⟨powerIntervalFromScaled (118458905533034743/500000000000000000:ℚ) (1193402924720,1197287704517), powerIntervalFromScaled (226442856371411233/500000000000000000:ℚ) (3105801371161,3111358477026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177)⟩,⟨powerIntervalFromScaled (295104009144434743/500000000000000000:ℚ) (4591556337393,4597023450802), powerIntervalFromScaled (379328691183961233/500000000000000000:ℚ) (6651576455577,6655723987666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141)⟩,⟨powerIntervalFromScaled (74199711246234743/500000000000000000:ℚ) (598240927026,600822315748), powerIntervalFromScaled (176018056775461233/500000000000000000:ℚ) (2141294340221,2146345554646)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13692513365324,13713019494092)⟩,⟨powerIntervalFromScaled (267875676470583653/1000000000000000000:ℚ) (1430607697082,1434866885637), powerIntervalFromScaled (383921151770520937/1000000000000000000:ℚ) (2433672074587,2438935710024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707)⟩,⟨powerIntervalFromScaled (645838825809083653/1000000000000000000:ℚ) (5244536090942,5249713411133), powerIntervalFromScaled (735747261992720937/1000000000000000000:ℚ) (6357203431744,6361607633685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545)⟩,⟨powerIntervalFromScaled (186407134425283653/1000000000000000000:ℚ) (837652203198,840833826485), powerIntervalFromScaled (295948450770420937/1000000000000000000:ℚ) (1657349874931,1661910277796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13692513365324,13713019494092), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (31803561675289771/125000000000000000:ℚ) (1325872661607,1329974613120), powerIntervalFromScaled (374775865367766889/1000000000000000000:ℚ) (2348581947418,2353789612858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985)⟩,⟨powerIntervalFromScaled (82209335958552271/125000000000000000:ℚ) (5387034529014,5392131520498), powerIntervalFromScaled (750720015444366889/1000000000000000000:ℚ) (6549102719688,6553341904649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126)⟩,⟨powerIntervalFromScaled (22550839019289771/125000000000000000:ℚ) (798155125398,801245891764), powerIntervalFromScaled (293825856478666889/1000000000000000000:ℚ) (1639832689571,1644371603817)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879)⟩,⟨powerIntervalFromScaled (24194319336572423/100000000000000000:ℚ) (1230959042785,1234907576700), powerIntervalFromScaled (366603699955517163/1000000000000000000:ℚ) (2273377363332,2278531639688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007)⟩,⟨powerIntervalFromScaled (67119555385292423/100000000000000000:ℚ) (5551319809764,5556317052129), powerIntervalFromScaled (767548506951717163/1000000000000000000:ℚ) (6766971108840,6771012546679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035)⟩,⟨powerIntervalFromScaled (17576646445012423/100000000000000000:ℚ) (768036286876,771055763947), powerIntervalFromScaled (293067575242917163/1000000000000000000:ℚ) (1633589375543,1638120561935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620)⟩,⟨powerIntervalFromScaled (57606977407446881/250000000000000000:ℚ) (1145461129548,1149261886584), powerIntervalFromScaled (3594115380725279/10000000000000000:ℚ) (2207847969872,2212952626453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968)⟩,⟨powerIntervalFromScaled (171610802648746881/250000000000000000:ℚ) (5738485481321,5743360041155), powerIntervalFromScaled (7861305463096279/10000000000000000:ℚ) (7010197115041,7014005146547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480)⟩,⟨powerIntervalFromScaled (43123967310946881/250000000000000000:ℚ) (747033340355,750002037675), powerIntervalFromScaled (2936817230354279/10000000000000000:ℚ) (1638645374559,1643182821976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206)⟩,⟨powerIntervalFromScaled (109945207605236829/500000000000000000:ℚ) (1068983997102,1072644302545), powerIntervalFromScaled (88301491427253881/250000000000000000:ℚ) (2151806835564,2156866699454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491)⟩,⟨powerIntervalFromScaled (351713714190986829/500000000000000000:ℚ) (5949309784925,5954034998396), powerIntervalFromScaled (201610732248478881/250000000000000000:ℚ) (7279220827626,7282755699671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312)⟩,⟨powerIntervalFromScaled (85302006549936829/500000000000000000:ℚ) (734970376057,737909500663), powerIntervalFromScaled (73919022440128881/250000000000000000:ℚ) (1655098798317,1659656455683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (410816703150891/1953125000000000:ℚ) (1001147528763,1004676251249), powerIntervalFromScaled (347993295635091609/1000000000000000000:ℚ) (2105093036434,2110113858533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491), powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013)⟩,⟨powerIntervalFromScaled (22567425201686131/31250000000000000:ℚ) (6184632381887,6189177430208), powerIntervalFromScaled (828493753010791609/1000000000000000000:ℚ) (7574942691155,7578159792611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312), powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029)⟩,⟨powerIntervalFromScaled (5315613179761131/31250000000000000:ℚ) (731764958285,734696173891), powerIntervalFromScaled (299058163939491609/1000000000000000000:ℚ) (1683121633096,1687713136258)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007)⟩,⟨powerIntervalFromScaled (201778256654483139/1000000000000000000:ℚ) (941590695987,944998103113), powerIntervalFromScaled (343779588147990241/1000000000000000000:ℚ) (2067574088195,2072562406273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943)⟩,⟨powerIntervalFromScaled (742642800260883139/1000000000000000000:ℚ) (6445351841859,6449681326578), powerIntervalFromScaled (852290827612090241/1000000000000000000:ℚ) (7898313957834,7901163416611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254)⟩,⟨powerIntervalFromScaled (170991087229783139/1000000000000000000:ℚ) (737433303327,740378490363), powerIntervalFromScaled (303835154725390241/1000000000000000000:ℚ) (1722959920229,1727598313324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (194217583446646313/1000000000000000000:ℚ) (889976071301,893273683465), powerIntervalFromScaled (340570669601155417/1000000000000000000:ℚ) (2039148187263,2044111186291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484)⟩,⟨powerIntervalFromScaled (764891745983346313/1000000000000000000:ℚ) (6732422935368,6736496454492), powerIntervalFromScaled (877841693310455417/1000000000000000000:ℚ) (8250334163091,8252760445836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704)⟩,⟨powerIntervalFromScaled (173286492061346313/1000000000000000000:ℚ) (752093291627,755074304412), powerIntervalFromScaled (310014011618155417/1000000000000000000:ℚ) (1774932954863,1779630405817)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944)⟩,⟨powerIntervalFromScaled (18766272493974531/100000000000000000:ℚ) (845994521482,849194965315), powerIntervalFromScaled (338372149016028769/1000000000000000000:ℚ) (2019746223009,2024691592971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125)⟩,⟨powerIntervalFromScaled (78891288252164531/100000000000000000:ℚ) (7046853797649,7050625523579), powerIntervalFromScaled (905153639886828769/1000000000000000000:ℚ) (8632048556422,8633990071645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696)⟩,⟨powerIntervalFromScaled (17699363096454531/100000000000000000:ℚ) (775965171245,779003588146), powerIntervalFromScaled (317601442186228769/1000000000000000000:ℚ) (1839431587235,1844199097231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (168594716514512769/500000000000000000:ℚ) (2009333525249,2014269316568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (814714371289421271/1000000000000000000:ℚ) (7389703023526,7393121283721), powerIntervalFromScaled (467116861325912769/500000000000000000:ℚ) (9044545527404,9045934232685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (163301964028212769/500000000000000000:ℚ) (1916915744598,1921762851587)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (205466528712757311/250000000000000000:ℚ) (7485661050213,7488975980162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (133169205500160241/250000000000000000:ℚ) (3946466919120,3952080576639), powerIntervalFromScaled (367357369585899861/500000000000000000:ℚ) (6344038023210,6348453224921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467)⟩,⟨powerIntervalFromScaled (186483470024135241/250000000000000000:ℚ) (6487560847075,6491853900617), powerIntervalFromScaled (455970881795099861/500000000000000000:ℚ) (8727780633741,8729596483575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212)⟩,⟨powerIntervalFromScaled (172833650580510241/250000000000000000:ℚ) (5798950306630,5803783225124), powerIntervalFromScaled (438998268157149861/500000000000000000:ℚ) (8252482525578,8254906154272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (560727374276232831/1000000000000000000:ℚ) (4257059681655,4262621416130), powerIntervalFromScaled (184236548478662333/250000000000000000:ℚ) (6372501718494,6376893086325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (809832045889732831/1000000000000000000:ℚ) (7324424552906,7327912020640), powerIntervalFromScaled (237415808626737333/250000000000000000:ℚ) (9265918884009,9266998984790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1718719585404,1733124041212), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991)⟩,⟨powerIntervalFromScaled (729762472479732831/1000000000000000000:ℚ) (6281015601856,6285482879544), powerIntervalFromScaled (223826453224062333/250000000000000000:ℚ) (8493772887219,8495893047383)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (296580490846135161/500000000000000000:ℚ) (4625508846284,4630964226157), powerIntervalFromScaled (673244637472769033/1000000000000000000:ℚ) (5576355793094,5581337176552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349)⟩,⟨powerIntervalFromScaled (430187261384835161/500000000000000000:ℚ) (8009148959453,8011867714262), powerIntervalFromScaled (922063161987969033/1000000000000000000:ℚ) (8871152375241,8872777031047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2525093448493,2541617916991), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219)⟩,⟨powerIntervalFromScaled (382824398891335161/500000000000000000:ℚ) (6742261726146,6746326136528), powerIntervalFromScaled (842202799453169033/1000000000000000000:ℚ) (7760698548577,7763706983522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (568079348036133071/1000000000000000000:ℚ) (4339711975457,4345253949003), powerIntervalFromScaled (128436702621451027/200000000000000000:ℚ) (5200777468032,5205978275729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098)⟩,⟨powerIntervalFromScaled (853515568046633071/1000000000000000000:ℚ) (7915074249098,7917904094632), powerIntervalFromScaled (181851569928171027/200000000000000000:ℚ) (8689889018751,8691754800759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2989685459981,3006842544219), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947)⟩,⟨powerIntervalFromScaled (742838977261733071/1000000000000000000:ℚ) (6447865374085,6452192701135), powerIntervalFromScaled (162940795371151027/200000000000000000:ℚ) (7389563847792,7392982256479)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (301610249146912769/500000000000000000:ℚ) (4741774494716,4747186826353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (444338437857212769/500000000000000000:ℚ) (8401100945463,8403338912644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3495708263943,3513164790947), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (389059586802962769/500000000000000000:ℚ) (6904994156701,6908904752401)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830)⟩,⟨powerIntervalFromScaled (360421987017/1000000000000:ℚ) (2217017020953,2222128797534), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539)⟩,⟨powerIntervalFromScaled (7197737531461/10000000000000:ℚ) (6154518817853,6159087695724), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373)⟩,⟨powerIntervalFromScaled (5321623814627/10000000000000:ℚ) (3940841921310,3946456183243), powerIntervalFromScaled (169665931617546177/250000000000000000:ℚ) (5642741809843,5647680312051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (47182601941628973/200000000000000000:ℚ) (1185938902850,1189810798129), powerIntervalFromScaled (211373124075614839/500000000000000000:ℚ) (2805579023119,2811035815387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539), powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917)⟩,⟨powerIntervalFromScaled (126554632650888973/200000000000000000:ℚ) (5088669756832,5093928160157), powerIntervalFromScaled (391434388547664839/500000000000000000:ℚ) (6967302613350,6971152756672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5940595907409,5955276185373), powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612)⟩,⟨powerIntervalFromScaled (79740187056988973/200000000000000000:ℚ) (2573233995825,2578579646888), powerIntervalFromScaled (297493678527264839/500000000000000000:ℚ) (4646548446196,4651996363744)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (32880544364112667/250000000000000000:ℚ) (500581390160,502878382559), powerIntervalFromScaled (366087938772667169/1000000000000000000:ℚ) (2268657600181,2273808400253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268)⟩,⟨powerIntervalFromScaled (141623587084137667/250000000000000000:ℚ) (4321849783765,4327396233283), powerIntervalFromScaled (764155710003567169/1000000000000000000:ℚ) (6722861714969,6726944064819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7419562828810,7430065418612), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708)⟩,⟨powerIntervalFromScaled (70138650473137667/250000000000000000:ℚ) (1531681751092,1536081530278), powerIntervalFromScaled (529499452940167169/1000000000000000000:ℚ) (3911766329622,3917383519698)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (66546597221700139/500000000000000000:ℚ) (509433154060,511757049951), powerIntervalFromScaled (5400139187267597/20000000000000000:ℚ) (1447441861387,1451725204372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265)⟩,⟨powerIntervalFromScaled (293756981233400139/500000000000000000:ℚ) (4560651164787,4566128625095), powerIntervalFromScaled (14122171279825597/20000000000000000:ℚ) (5982814208452,5987514625954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9072289128296,9076476266708), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964390980136,9964559443858)⟩,⟨powerIntervalFromScaled (136798293903750139/500000000000000000:ℚ) (1475938093295,1480261642627), powerIntervalFromScaled (8383640698005597/20000000000000000:ℚ) (2770731264256,2776173325490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (104438338099330453/1000000000000000000:ℚ) (356164316358,357984867780), powerIntervalFromScaled (63616272746789759/250000000000000000:ℚ) (1326154205278,1330256596017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (578425257446530453/1000000000000000000:ℚ) (4456887302808,4462397148727), powerIntervalFromScaled (177358664646489759/250000000000000000:ℚ) (6024462523723,6029131718686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964390980136,9964559443858), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (234714076059730453/1000000000000000000:ℚ) (1177052588345,1180909050069), powerIntervalFromScaled (98573473885789759/250000000000000000:ℚ) (2531357079479,2536679366299)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (20523184789517689/250000000000000000:ℚ) (249635880516,251048270324), powerIntervalFromScaled (30670332137004369/125000000000000000:ℚ) (1256727356673,1260718615720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461)⟩,⟨powerIntervalFromScaled (143940525407992689/250000000000000000:ℚ) (4426628854712,4432147453009), powerIntervalFromScaled (89904688093629369/125000000000000000:ℚ) (6147751299389,6152325501616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532)⟩,⟨powerIntervalFromScaled (50200279431217689/250000000000000000:ℚ) (934867356371,938260712327), powerIntervalFromScaled (46866584685679369/125000000000000000:ℚ) (2350032720143,2355241378905)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (55689693274124981/500000000000000000:ℚ) (391653809945,393598606489), powerIntervalFromScaled (9994215763585691/50000000000000000:ℚ) (928573319403,931953454268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461), powerIntervalFromScaled (232871063/251936000:ℚ) (8470155321580,8476823123829)⟩,⟨powerIntervalFromScaled (307466611695524981/500000000000000000:ℚ) (4878315025046,4883671246350), powerIntervalFromScaled (34634893142345691/50000000000000000:ℚ) (5815838614481,5820659729699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11871447189437,11881149051532), powerIntervalFromScaled (1115394063/1007744000:ℚ) (12375536220070,12388102972590)⟩,⟨powerIntervalFromScaled (111902619257474981/500000000000000000:ℚ) (1097197100644,1100910164802), powerIntervalFromScaled (15895328071800691/50000000000000000:ℚ) (1842040818013,1846811088505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (53329354634406233/500000000000000000:ℚ) (367398543532,369258987355), powerIntervalFromScaled (99329634609039663/500000000000000000:ℚ) (920184566177,923546978160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8470155321580,8476823123829), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249)⟩,⟨powerIntervalFromScaled (310062840608156233/500000000000000000:ℚ) (4939244612357,4944573900646), powerIntervalFromScaled (350476770427489663/500000000000000000:ℚ) (5918449097286,5923196895153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1007744000:ℚ) (12375536220070,12388102972590), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719)⟩,⟨powerIntervalFromScaled (106234019734656233/500000000000000000:ℚ) (1016148626673,1019707037102), powerIntervalFromScaled (155207725502989663/500000000000000000:ℚ) (1778326837795,1783028063509)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (51795326331084743/500000000000000000:ℚ) (351905133541,353710419510), powerIntervalFromScaled (99545798431321979/500000000000000000:ℚ) (923142213611,926510887520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491)⟩,⟨powerIntervalFromScaled (313499649328734743/500000000000000000:ℚ) (5020275577026,5025567269681), powerIntervalFromScaled (355436791307021979/500000000000000000:ℚ) (6042509139605,6047164668773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12890616179666,12906211866719), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13416708432449,13435499587625)⟩,⟨powerIntervalFromScaled (101224211072034743/500000000000000000:ℚ) (946210838278,949627858415), powerIntervalFromScaled (152126156898521979/500000000000000000:ℚ) (1726453117869,1731095554770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (20437535852632487/200000000000000000:ℚ) (344892343632,346672322088), powerIntervalFromScaled (100595985996261233/500000000000000000:ℚ) (937554818074,940953799439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177)⟩,⟨powerIntervalFromScaled (127113284644632487/200000000000000000:ℚ) (5121864234292,5127105973459), powerIntervalFromScaled (361234116026661233/500000000000000000:ℚ) (6188559789838,6193101713778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13416708432449,13435499587625), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141)⟩,⟨powerIntervalFromScaled (38751565485352487/200000000000000000:ℚ) (886867830491,890158686964), powerIntervalFromScaled (149713444136311233/500000000000000000:ℚ) (1686185934517,1690781095191)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (102461668595783653/1000000000000000000:ℚ) (346258304010,348043228916), powerIntervalFromScaled (204970586214120937/1000000000000000000:ℚ) (963663947227,967116971124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707)⟩,⟨powerIntervalFromScaled (645838825809083653/1000000000000000000:ℚ) (5244536090942,5249713411133), powerIntervalFromScaled (735747261992720937/1000000000000000000:ℚ) (6357203431744,6361607633685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13953833975984,13975989584141), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545)⟩,⟨powerIntervalFromScaled (186407134425283653/1000000000000000000:ℚ) (837652203198,840833826485), powerIntervalFromScaled (295948450770420937/1000000000000000000:ℚ) (1657349874931,1661910277796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (13052996214114771/125000000000000000:ℚ) (356091984999,357912277831), powerIntervalFromScaled (210437190754766889/1000000000000000000:ℚ) (1001843475847,1005373583225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985)⟩,⟨powerIntervalFromScaled (82209335958552271/125000000000000000:ℚ) (5387034529014,5392131520498), powerIntervalFromScaled (750720015444366889/1000000000000000000:ℚ) (6549102719688,6553341904649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14502013454215,14527704914545), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126)⟩,⟨powerIntervalFromScaled (22550839019289771/125000000000000000:ℚ) (798155125398,801245891764), powerIntervalFromScaled (293825856478666889/1000000000000000000:ℚ) (1639832689571,1644371603817)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (10808544691612423/100000000000000000:ℚ) (374676432368,376562437403), powerIntervalFromScaled (217601133047317163/1000000000000000000:ℚ) (1052595965708,1056225103641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007)⟩,⟨powerIntervalFromScaled (67119555385292423/100000000000000000:ℚ) (5551319809764,5556317052129), powerIntervalFromScaled (767548506951717163/1000000000000000000:ℚ) (6766971108840,6771012546679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15061267169807,15090668260126), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035)⟩,⟨powerIntervalFromScaled (17576646445012423/100000000000000000:ℚ) (768036286876,771055763947), powerIntervalFromScaled (293067575242917163/1000000000000000000:ℚ) (1633589375543,1638120561935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (28364129946796881/250000000000000000:ℚ) (402483653952,404465360497), powerIntervalFromScaled (2264713889315279/10000000000000000:ℚ) (1116546566876,1120295170532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968)⟩,⟨powerIntervalFromScaled (171610802648746881/250000000000000000:ℚ) (5738485481321,5743360041155), powerIntervalFromScaled (7861305463096279/10000000000000000:ℚ) (7010197115041,7014005146547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15631615095843,15664901938035), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480)⟩,⟨powerIntervalFromScaled (43123967310946881/250000000000000000:ℚ) (747033340355,750002037675), powerIntervalFromScaled (2936817230354279/10000000000000000:ℚ) (1638645374559,1643182821976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (60273599221736829/500000000000000000:ℚ) (440162352219,442269065020), powerIntervalFromScaled (59264147787428881/250000000000000000:ℚ) (1194435019285,1198321575064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491)⟩,⟨powerIntervalFromScaled (351713714190986829/500000000000000000:ℚ) (5949309784925,5954034998396), powerIntervalFromScaled (201610732248478881/250000000000000000:ℚ) (7279220827626,7282755699671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16213076886918,16250427913480), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312)⟩,⟨powerIntervalFromScaled (85302006549936829/500000000000000000:ℚ) (734970376057,737909500663), powerIntervalFromScaled (73919022440128881/250000000000000000:ℚ) (1655098798317,1659656455683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (2021361167979003/15625000000000000:ℚ) (488520607609,490780556041), powerIntervalFromScaled (249365054683591609/1000000000000000000:ℚ) (1287106389399,1291146980359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491), powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013)⟩,⟨powerIntervalFromScaled (22567425201686131/31250000000000000:ℚ) (6184632381887,6189177430208), powerIntervalFromScaled (828493753010791609/1000000000000000000:ℚ) (7574942691155,7578159792611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16805671889677,16847267811312), powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029)⟩,⟨powerIntervalFromScaled (5315613179761131/31250000000000000:ℚ) (731764958285,734696173891), powerIntervalFromScaled (299058163939491609/1000000000000000000:ℚ) (1683121633096,1687713136258)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665)⟩,⟨powerIntervalFromScaled (139925550088683139/1000000000000000000:ℚ) (548505920371,550945806916), powerIntervalFromScaled (263404799384690241/1000000000000000000:ℚ) (1395501153735,1399708989852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943)⟩,⟨powerIntervalFromScaled (742642800260883139/1000000000000000000:ℚ) (6445351841859,6449681326578), powerIntervalFromScaled (852290827612090241/1000000000000000000:ℚ) (7898313957834,7901163416611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17409419152827,17455442927029), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254)⟩,⟨powerIntervalFromScaled (170991087229783139/1000000000000000000:ℚ) (737433303327,740378490363), powerIntervalFromScaled (303835154725390241/1000000000000000000:ℚ) (1722959920229,1727598313324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (152231460164146313/1000000000000000000:ℚ) (621184771283,623829267535), powerIntervalFromScaled (279183570272255417/1000000000000000000:ℚ) (1520645159637,1525030096438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484)⟩,⟨powerIntervalFromScaled (764891745983346313/1000000000000000000:ℚ) (6732422935368,6736496454492), powerIntervalFromScaled (877841693310455417/1000000000000000000:ℚ) (8250334163091,8252760445836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18024337436658,18074974237254), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704)⟩,⟨powerIntervalFromScaled (173286492061346313/1000000000000000000:ℚ) (752093291627,755074304412), powerIntervalFromScaled (310014011618155417/1000000000000000000:ℚ) (1774932954863,1779630405817)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613)⟩,⟨powerIntervalFromScaled (16629349727284531/100000000000000000:ℚ) (707723292500,710594495446), powerIntervalFromScaled (296708855806228769/1000000000000000000:ℚ) (1663639879998,1668207929607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125)⟩,⟨powerIntervalFromScaled (78891288252164531/100000000000000000:ℚ) (7046853797649,7050625523579), powerIntervalFromScaled (905153639886828769/1000000000000000000:ℚ) (8632048556422,8633990071645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18650445222117,18705882409704), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696)⟩,⟨powerIntervalFromScaled (17699363096454531/100000000000000000:ℚ) (775965171245,779003588146), powerIntervalFromScaled (317601442186228769/1000000000000000000:ℚ) (1839431587235,1844199097231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (157993952199762769/500000000000000000:ℚ) (1825653256705,1830406095475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (814714371289421271/1000000000000000000:ℚ) (7389703023526,7393121283721), powerIntervalFromScaled (467116861325912769/500000000000000000:ℚ) (9044545527404,9045934232685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19287760719438,19348187812696), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (163301964028212769/500000000000000000:ℚ) (1916915744598,1921762851587)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T10Pack4Fast.wy smallRowParametersB0T10Pack4Fast.wz smallRowParametersB0T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7909385273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3346473273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-953/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7440001273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6232809273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-146757/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8073298273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7772098273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-303057/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB0T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
