-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:36.380923+00:00
-- url     : https://prove2.me/submissions/799694dc-5c4b-42c8-8633-d04c99b25ff7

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

def smallRowParametersB9T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(4865408273129/8000000000000:ℚ),(4569224273129/8000000000000:ℚ),(44607/200000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059), powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102)⟩,⟨powerIntervalFromScaled (112473019637740771/250000000000000000:ℚ) (3123995006991,3129178387845), powerIntervalFromScaled (350712767832547427/500000000000000000:ℚ) (5965591666414,5969984400843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260)⟩,⟨powerIntervalFromScaled (305128732641829513/500000000000000000:ℚ) (4870503698742,4875498821314), powerIntervalFromScaled (183337614890185317/250000000000000000:ℚ) (6365169917210,6369268455287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260), powerIntervalFromScaled (41369943763/102789888000:ℚ) (1350255586808,1362600793511)⟩,⟨powerIntervalFromScaled (671571297901894803/1000000000000000000:ℚ) (5599364761915,5603993705355), powerIntervalFromScaled (733812352831642527/1000000000000000000:ℚ) (6371010404405,6375104371851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/685265920:ℚ) (1584981102787,1598307519890)⟩,⟨powerIntervalFromScaled (648000625263994803/1000000000000000000:ℚ) (5315410453523,5320199166431), powerIntervalFromScaled (711067804898342527/1000000000000000000:ℚ) (6085418838680,6089727236675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/102789888000:ℚ) (1350255586808,1362600793511), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (342723552997797831/500000000000000000:ℚ) (5768676781036,5773200630728), powerIntervalFromScaled (747236650138496209/1000000000000000000:ℚ) (6541487335699,6545444561713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1584981102787,1598307519890), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (330685080919747831/500000000000000000:ℚ) (5475904044403,5480605036821), powerIntervalFromScaled (723764098540596209/1000000000000000000:ℚ) (6244333564404,6248524943825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856)⟩,⟨powerIntervalFromScaled (173672505311616113/250000000000000000:ℚ) (5882332043182,5886781363203), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856), powerIntervalFromScaled (32830524477/68526592000:ℚ) (1981167118306,1995799568796)⟩,⟨powerIntervalFromScaled (713548870473418721/1000000000000000000:ℚ) (6116372347268,6120658410936), powerIntervalFromScaled (372805023118901351/500000000000000000:ℚ) (6520755835131,6524730031289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627)⟩,⟨powerIntervalFromScaled (689115523090318721/1000000000000000000:ℚ) (5813702157988,5818196860126), powerIntervalFromScaled (360654977444651351/500000000000000000:ℚ) (6213515947140,6217730474144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635)⟩,⟨powerIntervalFromScaled (657574122189518721/1000000000000000000:ℚ) (5430182755708,5434909428938), powerIntervalFromScaled (345887708905851351/500000000000000000:ℚ) (5846417694535,5850890906298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (32830524477/68526592000:ℚ) (1981167118306,1995799568796), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666)⟩,⟨powerIntervalFromScaled (89331857795872609/125000000000000000:ℚ) (6130186438578,6134462462716), powerIntervalFromScaled (186654869817912687/250000000000000000:ℚ) (6533618899810,6537582577705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (86276619104635109/125000000000000000:ℚ) (5827193087471,5831678959286), powerIntervalFromScaled (180561992222112687/250000000000000000:ℚ) (6225289303049,6229495012537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (82083043752535109/125000000000000000:ℚ) (5419242897089,5423975633929), powerIntervalFromScaled (172692145807437687/250000000000000000:ℚ) (5834027302933,5838508684517)⟩⟩]))

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970)⟩,⟨powerIntervalFromScaled (142921646259438619/200000000000000000:ℚ) (6129603808625,6133880257092), powerIntervalFromScaled (746477753727620011/1000000000000000000:ℚ) (6531812431445,6535777588685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684)⟩,⟨powerIntervalFromScaled (138042791645158619/200000000000000000:ℚ) (5827205451415,5831691315117), powerIntervalFromScaled (722090444816720011/1000000000000000000:ℚ) (6223311672875,6227518865702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355)⟩,⟨powerIntervalFromScaled (130918138391738619/200000000000000000:ℚ) (5394333369969,5399079795916), powerIntervalFromScaled (688598370027220011/1000000000000000000:ℚ) (5807348088094,5811846933774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106)⟩,⟨powerIntervalFromScaled (178352491491034051/250000000000000000:ℚ) (6114638088884,6118925409805), powerIntervalFromScaled (745185954452296449/1000000000000000000:ℚ) (6515354063626,6519332666103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (172280035251509051/250000000000000000:ℚ) (5813758906435,5818253571522), powerIntervalFromScaled (720839138737196449/1000000000000000000:ℚ) (6207609195909,6211828134743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (162838599402809051/250000000000000000:ℚ) (5355529806919,5360297230853), powerIntervalFromScaled (685266150921996449/1000000000000000000:ℚ) (5766458618258,5770983890995)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106), powerIntervalFromScaled (22218584431/41115955200:ℚ) (2581981964311,2597922218977)⟩,⟨powerIntervalFromScaled (711061250520540109/1000000000000000000:ℚ) (6085337132184,6089645588838), powerIntervalFromScaled (742745383516777007/1000000000000000000:ℚ) (6484295146579,6488298960458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (40954383353/68526592000:ℚ) (3222335576824,3238965735251)⟩,⟨powerIntervalFromScaled (646956898893140109/1000000000000000000:ℚ) (5302944232462,5307739472789), powerIntervalFromScaled (680773501018577007/1000000000000000000:ℚ) (5711473175996,5716033334632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (22218584431/41115955200:ℚ) (2581981964311,2597922218977), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148)⟩,⟨powerIntervalFromScaled (176890867216529523/250000000000000000:ℚ) (6041783093095,6046122595165), powerIntervalFromScaled (92394695655452571/125000000000000000:ℚ) (6438720829162,6442761253292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/68526592000:ℚ) (3222335576824,3238965735251), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (160349953831079523/250000000000000000:ℚ) (5236725425967,5241554636984), powerIntervalFromScaled (84390275499040071/125000000000000000:ℚ) (5642542098015,5647144924738)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592)⟩,⟨powerIntervalFromScaled (685414013385378621/1000000000000000000:ℚ) (5768271109007,5772795219046), powerIntervalFromScaled (745481424738262577/1000000000000000000:ℚ) (6519117400122,6523092933454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (662121659105278621/1000000000000000000:ℚ) (5484969671126,5489665506817), powerIntervalFromScaled (721600211352362577/1000000000000000000:ℚ) (6217158315405,6221370117890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685)⟩,⟨powerIntervalFromScaled (615101087176078621/1000000000000000000:ℚ) (4926914559538,4931886610123), powerIntervalFromScaled (679371431659362577/1000000000000000000:ℚ) (5694347125068,5698917995830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801)⟩,⟨powerIntervalFromScaled (67157985728781873/100000000000000000:ℚ) (5599468714926,5604097596056), powerIntervalFromScaled (73141787349863903/100000000000000000:ℚ) (6340751228305,6344868793169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (59707814513221873/100000000000000000:ℚ) (4718047458489,4723100248154), powerIntervalFromScaled (66112608668873903/100000000000000000:ℚ) (5472960675006,5477663337083)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (153003109614144511/250000000000000000:ℚ) (4890919326160,4895906205651), powerIntervalFromScaled (728621688751615623/1000000000000000000:ℚ) (6305472892867,6309617709653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (148003328024944511/250000000000000000:ℚ) (4659863987831,4664936947655), powerIntervalFromScaled (706186354693415623/1000000000000000000:ℚ) (6024662328687,6029013912245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (350979054643962769/500000000000000000:ℚ) (5972190595179,5976578773717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (573742208770815623/1000000000000000000:ℚ) (4451863340871,4456999851860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (93885377223541113/250000000000000000:ℚ) (2401252507207,2406138654244), powerIntervalFromScaled (110545254264152571/125000000000000000:ℚ) (8361039361664,8363172215133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (137500768332516113/250000000000000000:ℚ) (4186107480080,4191304947565), powerIntervalFromScaled (134984074888490071/125000000000000000:ℚ) (11182575766352,11184359435899)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164)⟩,⟨powerIntervalFromScaled (687430812291494803/1000000000000000000:ℚ) (5793010747705,5797518906497), powerIntervalFromScaled (978936969435696209/1000000000000000000:ℚ) (9694672562582,9695100924880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677)⟩,⟨powerIntervalFromScaled (406183293884679513/500000000000000000:ℚ) (7388273170599,7391460469775), powerIntervalFromScaled (281682672556935317/250000000000000000:ℚ) (11895281546477,11898227838874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (508060481214979513/500000000000000000:ℚ) (10235343349028,10235683096680), powerIntervalFromScaled (335586389012185317/250000000000000000:ℚ) (15345621392849,15355001665859)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677), powerIntervalFromScaled (9475456273/6046464000:ℚ) (26746445005276,26866868686922)⟩,⟨powerIntervalFromScaled (492713456611061281/500000000000000000:ℚ) (9788433509616,9788731765116), powerIntervalFromScaled (579007023593197427/500000000000000000:ℚ) (12378689181902,12382459025824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931)⟩,⟨powerIntervalFromScaled (428295452148211281/500000000000000000:ℚ) (7981350948776,7983915644444), powerIntervalFromScaled (509167362793647427/500000000000000000:ℚ) (10267794518960,10268181724649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (9475456273/6046464000:ℚ) (26746445005276,26866868686922), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538)⟩,⟨powerIntervalFromScaled (1050571445355982697/1000000000000000000:ℚ) (10743962853474,10745063045435), powerIntervalFromScaled (122953385529258327/100000000000000000:ℚ) (13506151722491,13511945503758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (912133611905982697/1000000000000000000:ℚ) (8746218310961,8747887999506), powerIntervalFromScaled (107982223088108327/100000000000000000:ℚ) (11181817103737,11183599569571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538), powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300)⟩,⟨powerIntervalFromScaled (5578546691294019/5000000000000000:ℚ) (11726413110130,11729078272715), powerIntervalFromScaled (1301104742509169573/1000000000000000000:ℚ) (14664672820215,14672686513523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (6696898906895519/5000000000000000:ℚ) (15296330420944,15305610299034), powerIntervalFromScaled (1532007424791469573/1000000000000000000:ℚ) (18598176138668,18614649993031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300), powerIntervalFromScaled (337917199187/205579776000:ℚ) (29693917622149,29841853805804)⟩,⟨powerIntervalFromScaled (150986273025083523/125000000000000000:ℚ) (13161720304186,13166880971955), powerIntervalFromScaled (1311163338604665429/1000000000000000000:ℚ) (14829863714573,14838204850203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296)⟩,⟨powerIntervalFromScaled (131163505676258523/125000000000000000:ℚ) (10725174517573,10726245996496), powerIntervalFromScaled (1145801445753865429/1000000000000000000:ℚ) (12189257719135,12192701565724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (179573157027796023/125000000000000000:ℚ) (16937358495670,16950098608630), powerIntervalFromScaled (1544630789577165429/1000000000000000000:ℚ) (18821493883972,18838486401671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (337917199187/205579776000:ℚ) (29693917622149,29841853805804), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126)⟩,⟨powerIntervalFromScaled (310279392844015771/250000000000000000:ℚ) (13691630259899,13697770199371), powerIntervalFromScaled (1346290314647326843/1000000000000000000:ℚ) (15411259747652,15420774062951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (269325582653490771/250000000000000000:ℚ) (11143882087460,11145604458593), powerIntervalFromScaled (1175550415935926843/1000000000000000000:ℚ) (12652289038438,12656537025496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (368082902126665771/250000000000000000:ℚ) (17553827806194,17567927800625), powerIntervalFromScaled (1582327239356326843/1000000000000000000:ℚ) (19493307500369,19511883000410)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126), powerIntervalFromScaled (114739291183/68526592000:ℚ) (30919903738253,31079688935377)⟩,⟨powerIntervalFromScaled (1274338221479443383/1000000000000000000:ℚ) (14227919363864,14235080218483), powerIntervalFromScaled (172677499110134049/125000000000000000:ℚ) (15999638238244,16010371754619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1105210713228343383/1000000000000000000:ℚ) (11566257383959,11568659132275), powerIntervalFromScaled (150652643664084049/125000000000000000:ℚ) (13119438986871,13124522816875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (114739291183/68526592000:ℚ) (30919903738253,31079688935377), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016)⟩,⟨powerIntervalFromScaled (163443831834987153/125000000000000000:ℚ) (14770466586735,14778689680587), powerIntervalFromScaled (1416550752534514823/1000000000000000000:ℚ) (16594876341954,16606874759278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (141628942324562153/125000000000000000:ℚ) (11992161067197,11995270193206), powerIntervalFromScaled (1234811839119014823/1000000000000000000:ℚ) (13590564783572,13596515656233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389)⟩,⟨powerIntervalFromScaled (167594178253631523/125000000000000000:ℚ) (15319154139949,15328480476769), powerIntervalFromScaled (1451681011294904101/1000000000000000000:ℚ) (17196854329732,17210163024910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (197443821045844023/125000000000000000:ℚ) (19443571866763,19462029026287), powerIntervalFromScaled (1695454248097304101/1000000000000000000:ℚ) (21552964714756,21576595141230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227)⟩,⟨powerIntervalFromScaled (1373945124036941411/1000000000000000000:ℚ) (15873867282681,15884337544997), powerIntervalFromScaled (1486809223719931581/1000000000000000000:ℚ) (17805455408334,17820119434012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1188404079698041411/1000000000000000000:ℚ) (12854013166048,12858619113305), powerIntervalFromScaled (1293746059712531581/1000000000000000000:ℚ) (14544189112171,14551965658195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1615278598746041411/1000000000000000000:ℚ) (20086550726263,20106551650288), powerIntervalFromScaled (1733170417769231581/1000000000000000000:ℚ) (22253866601625,22279282860676)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105)⟩,⟨powerIntervalFromScaled (1407124369329274201/1000000000000000000:ℚ) (16434494145313,16446148693715), powerIntervalFromScaled (760966939871420529/500000000000000000:ℚ) (18420565555682,18436629639093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1215952662568274201/1000000000000000000:ℚ) (13289699270749,13295093695250), powerIntervalFromScaled (661543085480470529/500000000000000000:ℚ) (15026417873035,15035152044676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1650998440010174201/1000000000000000000:ℚ) (20735877511027,20757467320583), powerIntervalFromScaled (885443785210120529/500000000000000000:ℚ) (22961754851466,22989006800733)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105), powerIntervalFromScaled (238929593909/137053184000:ℚ) (33777226486821,33965482946837)⟩,⟨powerIntervalFromScaled (291193055707799523/200000000000000000:ℚ) (17270725114251,17284196695615), powerIntervalFromScaled (381031280265197793/250000000000000000:ℚ) (18459154840599,18475307747103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722)⟩,⟨powerIntervalFromScaled (251816576991719523/200000000000000000:ℚ) (13980849384251,13987536242781), powerIntervalFromScaled (330588614037322793/250000000000000000:ℚ) (15014331892785,15023041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (340476835700519523/200000000000000000:ℚ) (21681221415275,21705176221133), powerIntervalFromScaled (443594188108372793/250000000000000000:ℚ) (23027590235136,23055014510107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (238929593909/137053184000:ℚ) (33777226486821,33965482946837), powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868)⟩,⟨powerIntervalFromScaled (1472716088304595951/1000000000000000000:ℚ) (17560495763245,17574610637900), powerIntervalFromScaled (192688653899161717/125000000000000000:ℚ) (18766193445669,18783057171367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1272948289815095951/1000000000000000000:ℚ) (14205352576278,14212469881050), powerIntervalFromScaled (167099390566174217/125000000000000000:ℚ) (15253414036503,15262606688238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1720408981066195951/1000000000000000000:ℚ) (22015929187995,22040735613386), powerIntervalFromScaled (224132490788061717/125000000000000000:ℚ) (23381112424246,23409466638442)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868), powerIntervalFromScaled (723089456089/411159552000:ℚ) (34430854550286,34625784212075)⟩,⟨powerIntervalFromScaled (1489463259842819909/1000000000000000000:ℚ) (17851705017214,17866473268277), powerIntervalFromScaled (389722848231400219/250000000000000000:ℚ) (19074775338090,19092360695176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386)⟩,⟨powerIntervalFromScaled (1286789987702019909/1000000000000000000:ℚ) (14430583366279,14438137609809), powerIntervalFromScaled (337803334164175219/250000000000000000:ℚ) (15493298497893,15502980909109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1738431192586619909/1000000000000000000:ℚ) (22352186303547,22377855620924), powerIntervalFromScaled (452935567736950219/250000000000000000:ℚ) (23736297169916,23765593398337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (723089456089/411159552000:ℚ) (34430854550286,34625784212075), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021)⟩,⟨powerIntervalFromScaled (23534478601384759/15625000000000000:ℚ) (18144339818572,18159771488421), powerIntervalFromScaled (315254286249032781/200000000000000000:ℚ) (19384887238557,19403204998473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (40643993601791393/31250000000000000:ℚ) (14656526527605,14664524141877), powerIntervalFromScaled (273121779076272781/200000000000000000:ℚ) (15733969661988,15744148775893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (54889082710778893/31250000000000000:ℚ) (22689979895683,22716523334488), powerIntervalFromScaled (366084721502092781/200000000000000000:ℚ) (24093131363268,24123381637961)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021), powerIntervalFromScaled (729390130451/411159552000:ℚ) (35091295458094,35293026015001)⟩,⟨powerIntervalFromScaled (1522946039329391811/1000000000000000000:ℚ) (18438387254293,18454492344541), powerIntervalFromScaled (1593649173021943821/1000000000000000000:ℚ) (19696516009845,19715576903232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1314401530957891811/1000000000000000000:ℚ) (14883166989614,14891614346146), powerIntervalFromScaled (1379981605526743821/1000000000000000000:ℚ) (15975412067461,15986094765209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1774467179002891811/1000000000000000000:ℚ) (23029297225371,23056725972014), powerIntervalFromScaled (1849103759051443821/1000000000000000000:ℚ) (24451602020934,24482818330951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (729390130451/411159552000:ℚ) (35091295458094,35293026015001), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081)⟩,⟨powerIntervalFromScaled (1539681327171790937/1000000000000000000:ℚ) (18733834552176,18750623023653), powerIntervalFromScaled (100689027935823779/62500000000000000:ℚ) (20009648653198,20029463369854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1328171015085890937/1000000000000000000:ℚ) (15110489833942,15119393243859), powerIntervalFromScaled (87145704615873779/62500000000000000:ℚ) (16217610403025,16228803503770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1792480626569390937/1000000000000000000:ℚ) (23370125677821,23398450875665), powerIntervalFromScaled (116736409406623779/62500000000000000:ℚ) (24811696282168,24843890573523)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081), powerIntervalFromScaled (245230268271/137053184000:ℚ) (35758560449932,35967220409138)⟩,⟨powerIntervalFromScaled (194551542063666371/125000000000000000:ℚ) (19030669077254,19048150849987), powerIntervalFromScaled (1628397083628261673/1000000000000000000:ℚ) (20324272304844,20344851493682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (167739508711978871/125000000000000000:ℚ) (15338480290914,15347846005023), powerIntervalFromScaled (1408657709026161673/1000000000000000000:ℚ) (16460549503959,16472259764897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (245230268271/137053184000:ℚ) (35758560449932,35967220409138), powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904)⟩,⟨powerIntervalFromScaled (1573138911492002219/1000000000000000000:ℚ) (19328878328355,19347063281553), powerIntervalFromScaled (822883457647616451/500000000000000000:ℚ) (20640374232647,20661728501655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1355636518582502219/1000000000000000000:ℚ) (15567123736099,15576957944963), powerIntervalFromScaled (711480360786666451/500000000000000000:ℚ) (16704214348745,16716448465175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1828497625006302219/1000000000000000000:ℚ) (24056266096001,24086417454067), powerIntervalFromScaled (952567681034266451/500000000000000000:ℚ) (25536704768792,25570890688517)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999)⟩,⟨powerIntervalFromScaled (1589860897894881761/1000000000000000000:ℚ) (19628449934766,19647347906802), powerIntervalFromScaled (1663133776028349447/1000000000000000000:ℚ) (20957941832890,20980081749093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1369332187250081761/1000000000000000000:ℚ) (15796405686985,15806714521007), powerIntervalFromScaled (1437240123860249447/1000000000000000000:ℚ) (16948590055875,16961354661252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1846500858743581761/1000000000000000000:ℚ) (24401553428108,24432634409028), powerIntervalFromScaled (1923809041117849447/1000000000000000000:ℚ) (25901593861123,25936793341612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975)⟩,⟨powerIntervalFromScaled (160657814308881549/100000000000000000:ℚ) (19929371653032,19948992441438), powerIntervalFromScaled (840248750797744107/500000000000000000:ℚ) (21276962627152,21299898716581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (138300290288131549/100000000000000000:ℚ) (16026311799779,16037101329277), powerIntervalFromScaled (725747865026044107/500000000000000000:ℚ) (17193661880712,17206963546707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (186450037346201549/100000000000000000:ℚ) (24748302610468,24780324185278), powerIntervalFromScaled (971240338948944107/500000000000000000:ℚ) (26268056285772,26304281100512)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975), powerIntervalFromScaled (1493433969893/822319104000:ℚ) (36942728165436,37163826230402)⟩,⟨powerIntervalFromScaled (1631937184004396101/1000000000000000000:ℚ) (20388572457486,20409308743704), powerIntervalFromScaled (1680589075352465943/1000000000000000000:ℚ) (21278649084911,21301589401469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337)⟩,⟨powerIntervalFromScaled (1405295182300696101/1000000000000000000:ℚ) (16403428462142,16415016661956), powerIntervalFromScaled (1450025489545965943/1000000000000000000:ℚ) (17168335782152,17181581714811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464)⟩,⟨powerIntervalFromScaled (1891142702629696101/1000000000000000000:ℚ) (25264346820355,25297781061950), powerIntervalFromScaled (1943226615958665943/1000000000000000000:ℚ) (26282729970860,26318995994478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (1493433969893/822319104000:ℚ) (36942728165436,37163826230402), powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354)⟩,⟨powerIntervalFromScaled (1640335563606817269/1000000000000000000:ℚ) (20541368941778,20562479700538), powerIntervalFromScaled (52788260176112479/31250000000000000:ℚ) (21437866707701,21461206964357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1412152587919117269/1000000000000000000:ℚ) (16519984602177,16531822170011), powerIntervalFromScaled (22767089879248427/15625000000000000:ℚ) (17290199097413,17303713694542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1900183107306117269/1000000000000000000:ℚ) (25440208054876,25474127176494), powerIntervalFromScaled (61016140700199979/31250000000000000:ℚ) (26465689876110,26502470697857)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354), powerIntervalFromScaled (99982309617/54821273600:ℚ) (37284914926118,37509640078866)⟩,⟨powerIntervalFromScaled (1648732699922432833/1000000000000000000:ℚ) (20694498735772,20715986415083), powerIntervalFromScaled (1697858672908895739/1000000000000000000:ℚ) (21597438015144,21621180797572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956)⟩,⟨powerIntervalFromScaled (1419003684764632833/1000000000000000000:ℚ) (16636690711979,16648779146938), powerIntervalFromScaled (1464155936017895739/1000000000000000000:ℚ) (17412226260895,17426011114521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322)⟩,⟨powerIntervalFromScaled (1909222522091132833/1000000000000000000:ℚ) (25616430695219,25650837438186), powerIntervalFromScaled (1961805757254495739/1000000000000000000:ℚ) (26649033415677,26686331930604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (99982309617/54821273600:ℚ) (37284914926118,37509640078866), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665)⟩,⟨powerIntervalFromScaled (1657128574373878687/1000000000000000000:ℚ) (20847960351780,20869827394522), powerIntervalFromScaled (1706492097344443657/1000000000000000000:ℚ) (21757361495099,21781509383856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1425848451769378687/1000000000000000000:ℚ) (16753545044443,16765885838118), powerIntervalFromScaled (1471212018284943657/1000000000000000000:ℚ) (17534415482719,17548472177204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1918260927981778687/1000000000000000000:ℚ) (25793013260761,25827910360994), powerIntervalFromScaled (1971094360225543657/1000000000000000000:ℚ) (26832759083330,26870578181099)⟩⟩]))

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665), powerIntervalFromScaled (1506035318617/822319104000:ℚ) (37628816707459,37857201728167)⟩,⟨powerIntervalFromScaled (208190396059677713/125000000000000000:ℚ) (21001752309360,21024001153285), powerIntervalFromScaled (857562289606965417/500000000000000000:ℚ) (21917635642605,21942191213126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823)⟩,⟨powerIntervalFromScaled (179085858495490213/125000000000000000:ℚ) (16870545860423,16883140496901), powerIntervalFromScaled (739130988339765417/500000000000000000:ℚ) (17656764980920,17671095092963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466)⟩,⟨powerIntervalFromScaled (240912288258790213/125000000000000000:ℚ) (25969954277397,26005344465407), powerIntervalFromScaled (990191145571915417/500000000000000000:ℚ) (27016865379310,27055207944186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (1506035318617/822319104000:ℚ) (37628816707459,37857201728167), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483)⟩,⟨powerIntervalFromScaled (1673916463842270353/1000000000000000000:ℚ) (21155873135238,21178506212972), powerIntervalFromScaled (344751219777578213/200000000000000000:ℚ) (22078258959797,22103224782396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1439518912477470353/1000000000000000000:ℚ) (16987691428665,17000541384533), powerIntervalFromScaled (297061157782338213/200000000000000000:ℚ) (17779272981349,17793878079991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1936334637543870353/1000000000000000000:ℚ) (26147252277480,26183138278367), powerIntervalFromScaled (397933905986778213/200000000000000000:ℚ) (27201350810246,27240219721100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483), powerIntervalFromScaled (1512335992979/822319104000:ℚ) (37974434876114,38206512644416)⟩,⟨powerIntervalFromScaled (841154221084854351/500000000000000000:ℚ) (21310321363223,21333341102261), powerIntervalFromScaled (866193318417138249/500000000000000000:ℚ) (22239229955818,22264608595686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018)⟩,⟨powerIntervalFromScaled (723172282267704351/500000000000000000:ℚ) (17104980025700,17118086770048), powerIntervalFromScaled (746171716397238249/500000000000000000:ℚ) (17901937717593,17916819364223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269)⟩,⟨powerIntervalFromScaled (972684951841354351/500000000000000000:ℚ) (26324905799736,26361290333192), powerIntervalFromScaled (999478028309788249/500000000000000000:ℚ) (27386213889092,27425612019399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512335992979/822319104000:ℚ) (37974434876114,38206512644416), powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465)⟩,⟨powerIntervalFromScaled (1690699085252458111/1000000000000000000:ℚ) (21465095534129,21488504356837), powerIntervalFromScaled (870508086809203279/500000000000000000:ℚ) (22400547146747,22426341163953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1453163803460058111/1000000000000000000:ℚ) (17222409935784,17235774930215), powerIntervalFromScaled (749687443121703279/500000000000000000:ℚ) (18024757430903,18039917179260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1954404085860358111/1000000000000000000:ℚ) (26502913389212,26539799169520), powerIntervalFromScaled (1004120925661803279/500000000000000000:ℚ) (27571453135066,27611383352901)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465), powerIntervalFromScaled (506212222447/274106368000:ℚ) (38321770794112,38557574288825)⟩,⟨powerIntervalFromScaled (339817674994642247/200000000000000000:ℚ) (21620194195681,21643994519297), powerIntervalFromScaled (437411172475319103/250000000000000000:ℚ) (22562209055514,22588421004998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560)⟩,⟨powerIntervalFromScaled (291995321733702247/200000000000000000:ℚ) (17339979450802,17353604149434), powerIntervalFromScaled (376600031818694103/250000000000000000:ℚ) (18147730370101,18163169766280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472)⟩,⟨powerIntervalFromScaled (392687433108422247/200000000000000000:ℚ) (26681273597203,26718663333238), powerIntervalFromScaled (504381723566494103/250000000000000000:ℚ) (27757067073569,27797532241610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (506212222447/274106368000:ℚ) (38321770794112,38557574288825), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388)⟩,⟨powerIntervalFromScaled (1707476293304793717/1000000000000000000:ℚ) (21775615902455,21799810139087), powerIntervalFromScaled (1758272166439205893/1000000000000000000:ℚ) (22724214211823,22750846643401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1466782959672893717/1000000000000000000:ℚ) (17457686870201,17471572719674), powerIntervalFromScaled (1513419134005605893/1000000000000000000:ℚ) (18270854791518,18286575373975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1972469124284693717/1000000000000000000:ℚ) (26859984981192,26897881376418), powerIntervalFromScaled (2026811165763805893/1000000000000000000:ℚ) (27943054236141,27984057211663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388), powerIntervalFromScaled (1524937341703/822319104000:ℚ) (38670825818899,38910388117745)⟩,⟨powerIntervalFromScaled (1715862822309023729/1000000000000000000:ℚ) (21931359215797,21955949772424), powerIntervalFromScaled (1766898584083250117/1000000000000000000:ℚ) (22886561152088,22913616610445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437)⟩,⟨powerIntervalFromScaled (1473582836078923729/1000000000000000000:ℚ) (17575530500904,17589678940390), powerIntervalFromScaled (1520431884652450117/1000000000000000000:ℚ) (18394128958909,18410132258463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214)⟩,⟨powerIntervalFromScaled (1981499943735123729/1000000000000000000:ℚ) (27039046104779,27077451857252), powerIntervalFromScaled (2036094646230150117/1000000000000000000:ℚ) (28129413160386,28170956795261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524937341703/822319104000:ℚ) (38670825818899,38910388117745), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186)⟩,⟨powerIntervalFromScaled (86212397206775491/50000000000000000:ℚ) (22087422703733,22112411982205), powerIntervalFromScaled (1775523923777620717/1000000000000000000:ℚ) (23049248419336,23076729444029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (74018810879270491/50000000000000000:ℚ) (17693508657244,17707921118444), powerIntervalFromScaled (1527438357530520717/1000000000000000000:ℚ) (18517551143379,18533838683220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (99526480281505491/50000000000000000:ℚ) (27218455537623,27257373339990), powerIntervalFromScaled (2045377316173320717/1000000000000000000:ℚ) (28316142389913,28358229530611)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186), powerIntervalFromScaled (306247603213/164463820800:ℚ) (39021601303362,39264955582701)⟩,⟨powerIntervalFromScaled (866315820510637151/500000000000000000:ℚ) (22243804940906,22269195337944), powerIntervalFromScaled (1784148166559334767/1000000000000000000:ℚ) (23212274563148,23240183688603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635)⟩,⟨powerIntervalFromScaled (743581541991587151/500000000000000000:ℚ) (17811619660874,17826297568034), powerIntervalFromScaled (1534438531052734767/1000000000000000000:ℚ) (18641119623309,18657692919001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (306247603213/164463820800:ℚ) (39021601303362,39264955582701), powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983)⟩,⟨powerIntervalFromScaled (43525347382250639/25000000000000000:ℚ) (22400504508503,22426298415699), powerIntervalFromScaled (224096411694729771/125000000000000000:ℚ) (23375638139594,23403977895104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (37348585378863139/25000000000000000:ℚ) (17929861840709,17944806610618), powerIntervalFromScaled (192679047966204771/125000000000000000:ℚ) (18764832684292,18781693243779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983), powerIntervalFromScaled (512512896809/274106368000:ℚ) (39374098595870,39621278130428)⟩,⟨powerIntervalFromScaled (874697344675766257/500000000000000000:ℚ) (22557519994183,22583719797999), powerIntervalFromScaled (900696642996713441/500000000000000000:ℚ) (23539337711144,23568110620871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168)⟩,⟨powerIntervalFromScaled (750358595536316257/500000000000000000:ℚ) (18048233532847,18063446574847), powerIntervalFromScaled (774209947083713441/500000000000000000:ℚ) (18888688619048,18905837942658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (512512896809/274106368000:ℚ) (39374098595870,39621278130428), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134)⟩,⟨powerIntervalFromScaled (439443501425108271/250000000000000000:ℚ) (22714849991998,22741458073768), powerIntervalFromScaled (14480113001414469/8000000000000000:ℚ) (23703371846608,23732580429578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (376871097950083271/250000000000000000:ℚ) (18166733080495,18182215796487), powerIntervalFromScaled (12443208328544869/8000000000000000:ℚ) (19012685727365,19030125307815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134), powerIntervalFromScaled (1543839364789/822319104000:ℚ) (39728319040305,39979357202905)⟩,⟨powerIntervalFromScaled (1766151826915795883/1000000000000000000:ℚ) (22872493102330,22899511838259), powerIntervalFromScaled (1818633792508375177/1000000000000000000:ℚ) (23867739121065,23897385891169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105)⟩,⟨powerIntervalFromScaled (1514244997489695883/1000000000000000000:ℚ) (18285358833904,18301112618354), powerIntervalFromScaled (1562375803228375177/1000000000000000000:ℚ) (19136822316029,19154553638430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (1543839364789/822319104000:ℚ) (39728319040305,39979357202905), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252)⟩,⟨powerIntervalFromScaled (887264067830315417/500000000000000000:ℚ) (23030447931824,23057879692988), powerIntervalFromScaled (228406533684703221/125000000000000000:ℚ) (24032438115801,24062525581795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (760499494190615417/500000000000000000:ℚ) (18404109150301,18420135390244), powerIntervalFromScaled (196168019942340721/125000000000000000:ℚ) (19261096698752,19279121240613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252), powerIntervalFromScaled (1550140039151/822319104000:ℚ) (40084263976095,40339194237393)⟩,⟨powerIntervalFromScaled (891451457340343509/500000000000000000:ℚ) (23188713093314,23216560245663), powerIntervalFromScaled (1835869537661926619/1000000000000000000:ℚ) (24197467418232,24227998083735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600)⟩,⟨powerIntervalFromScaled (763873172401693509/500000000000000000:ℚ) (18522982393820,18539282468870), powerIntervalFromScaled (1576306088982626619/1000000000000000000:ℚ) (19385507196102,19403826427340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1550140039151/822319104000:ℚ) (40084263976095,40339194237393), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254)⟩,⟨powerIntervalFromScaled (895638073402125261/500000000000000000:ℚ) (23347287205765,23375552110118), powerIntervalFromScaled (368897115745254527/200000000000000000:ℚ) (24362825621850,24393801985342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (767243523585675261/500000000000000000:ℚ) (18641976935432,18658552217786), powerIntervalFromScaled (316652314127234527/200000000000000000:ℚ) (19510052135453,19528667518390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254), powerIntervalFromScaled (30518445363/16123904000:ℚ) (40441934738249,40700790666469)⟩,⟨powerIntervalFromScaled (899823907470540297/500000000000000000:ℚ) (23506168894200,23534853906250), powerIntervalFromScaled (370620074884431943/200000000000000000:ℚ) (24528511326148,24559935880972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918)⟩,⟨powerIntervalFromScaled (770610537993340297/500000000000000000:ℚ) (18761091152886,18777943007329), powerIntervalFromScaled (318042116733411943/200000000000000000:ℚ) (19634729850906,19653642840282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (30518445363/16123904000:ℚ) (40441934738249,40700790666469), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383)⟩,⟨powerIntervalFromScaled (56500559440055287/31250000000000000:ℚ) (23665356789635,23694464259950), powerIntervalFromScaled (1861713906587095369/1000000000000000000:ℚ) (24694523136566,24726398370924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (12093346967470853/7812500000000000:ℚ) (18880323430633,18897453214548), powerIntervalFromScaled (1597153107333695369/1000000000000000000:ℚ) (19759538683231,19778750726204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383), powerIntervalFromScaled (12501931103/6578552832:ℚ) (40801332657385,41064147918055)⟩,⟨powerIntervalFromScaled (113524149456083809/62500000000000000:ℚ) (23824849529027,23854381803046), powerIntervalFromScaled (1870326157143883797/1000000000000000000:ℚ) (24860859664422,24893188061377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462)⟩,⟨powerIntervalFromScaled (97166814712021309/62500000000000000:ℚ) (18999672159782,19017081223154), powerIntervalFromScaled (1604089120984583797/1000000000000000000:ℚ) (19884476979801,19903989515955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (12501931103/6578552832:ℚ) (40801332657385,41064147918055), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (912376632869137231/500000000000000000:ℚ) (23984645755200,24014605173235), powerIntervalFromScaled (1878937108100000351/1000000000000000000:ℚ) (25027519526859,25060303564334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (780691463705487231/500000000000000000:ℚ) (19119135738021,19136825423444), powerIntervalFromScaled (1611018604058100351/1000000000000000000:ℚ) (20009543094543,20029357555895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670)⟩,⟨powerIntervalFromScaled (97508597273540771/250000000000000000:ℚ) (2537417295180,2542380694668), powerIntervalFromScaled (330990168798947427/500000000000000000:ℚ) (5483264491634,5487961298899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932)⟩,⟨powerIntervalFromScaled (270563932358229513/500000000000000000:ℚ) (4088076644278,4093290606843), powerIntervalFromScaled (168458303522760317/250000000000000000:ℚ) (5626856572234,5631468941281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497)⟩,⟨powerIntervalFromScaled (598032675203294803/1000000000000000000:ℚ) (4729038168588,4734087033011), powerIntervalFromScaled (664970760004042527/1000000000000000000:ℚ) (5519382228706,5524058295849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/685265920:ℚ) (1584981102787,1598307519890)⟩,⟨powerIntervalFromScaled (648000625263994803/1000000000000000000:ℚ) (5315410453523,5320199166431), powerIntervalFromScaled (711067804898342527/1000000000000000000:ℚ) (6085418838680,6089727236675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (303831569999847831/500000000000000000:ℚ) (4840372964165,4845380029580), powerIntervalFromScaled (673954181501696209/1000000000000000000:ℚ) (5628328024517,5632939501047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1584981102787,1598307519890), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (330685080919747831/500000000000000000:ℚ) (5475904044403,5480605036821), powerIntervalFromScaled (723764098540596209/1000000000000000000:ℚ) (6244333564404,6248524943825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203)⟩,⟨powerIntervalFromScaled (153208150102941113/250000000000000000:ℚ) (4900469455711,4905452437509), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337)⟩,⟨powerIntervalFromScaled (629721551019318721/1000000000000000000:ℚ) (5098419523598,5103315821963), powerIntervalFromScaled (331968055789001351/500000000000000000:ℚ) (5506877538299,5511560824296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627)⟩,⟨powerIntervalFromScaled (689115523090318721/1000000000000000000:ℚ) (5813702157988,5818196860126), powerIntervalFromScaled (360654977444651351/500000000000000000:ℚ) (6213515947140,6217730474144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635)⟩,⟨powerIntervalFromScaled (657574122189518721/1000000000000000000:ℚ) (5430182755708,5434909428938), powerIntervalFromScaled (345887708905851351/500000000000000000:ℚ) (5846417694535,5850890906298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629)⟩,⟨powerIntervalFromScaled (78612922871335109/125000000000000000:ℚ) (5088773524434,5093674304056), powerIntervalFromScaled (165738978816037687/250000000000000000:ℚ) (5495039157316,5499729240252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (86276619104635109/125000000000000000:ℚ) (5827193087471,5831678959286), powerIntervalFromScaled (180561992222112687/250000000000000000:ℚ) (6225289303049,6229495012537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (82083043752535109/125000000000000000:ℚ) (5419242897089,5423975633929), powerIntervalFromScaled (172692145807437687/250000000000000000:ℚ) (5834027302933,5838508684517)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978)⟩,⟨powerIntervalFromScaled (125395835279278619/200000000000000000:ℚ) (5066110190062,5071021395867), powerIntervalFromScaled (660869770399820011/1000000000000000000:ℚ) (5469870220446,5474574633191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684)⟩,⟨powerIntervalFromScaled (138042791645158619/200000000000000000:ℚ) (5827205451415,5831691315117), powerIntervalFromScaled (722090444816720011/1000000000000000000:ℚ) (6223311672875,6227518865702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355)⟩,⟨powerIntervalFromScaled (130918138391738619/200000000000000000:ℚ) (5394333369969,5399079795916), powerIntervalFromScaled (688598370027220011/1000000000000000000:ℚ) (5807348088094,5811846933774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162)⟩,⟨powerIntervalFromScaled (155987683414634051/250000000000000000:ℚ) (5030505449151,5035432742911), powerIntervalFromScaled (657679653305796449/1000000000000000000:ℚ) (5431452197362,5436178164948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (172280035251509051/250000000000000000:ℚ) (5813758906435,5818253571522), powerIntervalFromScaled (720839138737196449/1000000000000000000:ℚ) (6207609195909,6211828134743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (162838599402809051/250000000000000000:ℚ) (5355529806919,5360297230853), powerIntervalFromScaled (685266150921996449/1000000000000000000:ℚ) (5766458618258,5770983890995)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162), powerIntervalFromScaled (63730447667/102789888000:ℚ) (3493594279875,3510334497466)⟩,⟨powerIntervalFromScaled (619820022671640109/1000000000000000000:ℚ) (4982068699650,4987017302731), powerIntervalFromScaled (653387724035677007/1000000000000000000:ℚ) (5379899384828,5384653668103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (40954383353/68526592000:ℚ) (3222335576824,3238965735251)⟩,⟨powerIntervalFromScaled (646956898893140109/1000000000000000000:ℚ) (5302944232462,5307739472789), powerIntervalFromScaled (680773501018577007/1000000000000000000:ℚ) (5711473175996,5716033334632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (63730447667/102789888000:ℚ) (3493594279875,3510334497466), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923)⟩,⟨powerIntervalFromScaled (153647295797154523/250000000000000000:ℚ) (4920943091967,4925917628598), powerIntervalFromScaled (80999541710902571/125000000000000000:ℚ) (5315359176338,5320147916180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/68526592000:ℚ) (3222335576824,3238965735251), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (160349953831079523/250000000000000000:ℚ) (5236725425967,5241554636984), powerIntervalFromScaled (84390275499040071/125000000000000000:ℚ) (5642542098015,5647144924738)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101)⟩,⟨powerIntervalFromScaled (589123319734478621/1000000000000000000:ℚ) (4626766098521,4631850071275), powerIntervalFromScaled (652565205001362577/1000000000000000000:ℚ) (5370037252139,5374796872289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (662121659105278621/1000000000000000000:ℚ) (5484969671126,5489665506817), powerIntervalFromScaled (721600211352362577/1000000000000000000:ℚ) (6217158315405,6221370117890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685)⟩,⟨powerIntervalFromScaled (615101087176078621/1000000000000000000:ℚ) (4926914559538,4931886610123), powerIntervalFromScaled (679371431659362577/1000000000000000000:ℚ) (5694347125068,5698917995830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446)⟩,⟨powerIntervalFromScaled (57217695442331873/100000000000000000:ℚ) (4434183197390,4439324480779), powerIntervalFromScaled (63514048502673903/100000000000000000:ℚ) (5162451739439,5167317633635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (59707814513221873/100000000000000000:ℚ) (4718047458489,4723100248154), powerIntervalFromScaled (66112608668873903/100000000000000000:ℚ) (5472960675006,5477663337083)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (126754558513794511/250000000000000000:ℚ) (3718186316574,3723431654829), powerIntervalFromScaled (629186388641115623/1000000000000000000:ℚ) (5092109443542,5097008676334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (148003328024944511/250000000000000000:ℚ) (4659863987831,4664936947655), powerIntervalFromScaled (706186354693415623/1000000000000000000:ℚ) (6024662328687,6029013912245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (298419224866062769/500000000000000000:ℚ) (4715288802233,4720342571407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (682510746124915623/1000000000000000000:ℚ) (5732715694326,5737262464458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (120881077813616113/250000000000000000:ℚ) (3469901038881,3475138313138), powerIntervalFromScaled (122619167809277571/125000000000000000:ℚ) (9723773030654,9724161149377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (137500768332516113/250000000000000000:ℚ) (4186107480080,4191304947565), powerIntervalFromScaled (134984074888490071/125000000000000000:ℚ) (11182575766352,11184359435899)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170)⟩,⟨powerIntervalFromScaled (783240970124494803/1000000000000000000:ℚ) (7005607571850,7009160930490), powerIntervalFromScaled (1067697544736296209/1000000000000000000:ℚ) (10999660069283,11001155661326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263)⟩,⟨powerIntervalFromScaled (450186706791629513/500000000000000000:ℚ) (8582446265124,8584315897574), powerIntervalFromScaled (301619357221585317/250000000000000000:ℚ) (13139334950078,13144454912755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (508060481214979513/500000000000000000:ℚ) (10235343349028,10235683096680), powerIntervalFromScaled (335586389012185317/250000000000000000:ℚ) (15345621392849,15355001665859)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501)⟩,⟨powerIntervalFromScaled (532232722981261281/500000000000000000:ℚ) (10951260234067,10952680324647), powerIntervalFromScaled (616402687322147427/500000000000000000:ℚ) (13558455173544,13564346202136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931)⟩,⟨powerIntervalFromScaled (428295452148211281/500000000000000000:ℚ) (7981350948776,7983915644444), powerIntervalFromScaled (509167362793647427/500000000000000000:ℚ) (10267794518960,10268181724649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957)⟩,⟨powerIntervalFromScaled (1124684457401782697/1000000000000000000:ℚ) (11863872294230,11866766036085), powerIntervalFromScaled (129906828333448327/100000000000000000:ℚ) (14631298796968,14639246658189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (912133611905982697/1000000000000000000:ℚ) (8746218310961,8747887999506), powerIntervalFromScaled (107982223088108327/100000000000000000:ℚ) (11181817103737,11183599569571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765)⟩,⟨powerIntervalFromScaled (5923001254509519/5000000000000000:ℚ) (12794212415016,12798711770475), powerIntervalFromScaled (1365078961655669573/1000000000000000000:ℚ) (15725089466601,15735250159325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (6696898906895519/5000000000000000:ℚ) (15296330420944,15305610299034), powerIntervalFromScaled (1532007424791469573/1000000000000000000:ℚ) (18598176138668,18614649993031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855)⟩,⟨powerIntervalFromScaled (158907589700983523/125000000000000000:ℚ) (14177968379108,14185032906141), powerIntervalFromScaled (1372243153209765429/1000000000000000000:ℚ) (15845273576261,15855684186835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296)⟩,⟨powerIntervalFromScaled (131163505676258523/125000000000000000:ℚ) (10725174517573,10726245996496), powerIntervalFromScaled (1145801445753865429/1000000000000000000:ℚ) (12189257719135,12192701565724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (179573157027796023/125000000000000000:ℚ) (16937358495670,16950098608630), powerIntervalFromScaled (1544630789577165429/1000000000000000000:ℚ) (18821493883972,18838486401671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256)⟩,⟨powerIntervalFromScaled (325403884545265771/250000000000000000:ℚ) (14673047599486,14681077829558), powerIntervalFromScaled (1404399230960326843/1000000000000000000:ℚ) (16388218930104,16399774676800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (269325582653490771/250000000000000000:ℚ) (11143882087460,11145604458593), powerIntervalFromScaled (1175550415935926843/1000000000000000000:ℚ) (12652289038438,12656537025496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (368082902126665771/250000000000000000:ℚ) (17553827806194,17567927800625), powerIntervalFromScaled (1582327239356326843/1000000000000000000:ℚ) (19493307500369,19511883000410)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525)⟩,⟨powerIntervalFromScaled (1331888429489443383/1000000000000000000:ℚ) (15172045615772,15181073362846), powerIntervalFromScaled (179560162449484049/125000000000000000:ℚ) (16935575761423,16948311987793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1105210713228343383/1000000000000000000:ℚ) (11566257383959,11568659132275), powerIntervalFromScaled (150652643664084049/125000000000000000:ℚ) (13119438986871,13124522816875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525), powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727)⟩,⟨powerIntervalFromScaled (170259713576449653/125000000000000000:ℚ) (15674826500534,15684883062452), powerIntervalFromScaled (1468487522905614823/1000000000000000000:ℚ) (17487204122152,17501155638192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (141628942324562153/125000000000000000:ℚ) (11992161067197,11995270193206), powerIntervalFromScaled (1234811839119014823/1000000000000000000:ℚ) (13590564783572,13596515656233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543)⟩,⟨powerIntervalFromScaled (174022716188531523/125000000000000000:ℚ) (16181257226278,16192373385397), powerIntervalFromScaled (1500416105210304101/1000000000000000000:ℚ) (18042966892020,18058167974295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (197443821045844023/125000000000000000:ℚ) (19443571866763,19462029026287), powerIntervalFromScaled (1695454248097304101/1000000000000000000:ℚ) (21552964714756,21576595141230)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644)⟩,⟨powerIntervalFromScaled (1437182731281236613/1000000000000000000:ℚ) (16947605629277,16960368087511), powerIntervalFromScaled (1501678026761631581/1000000000000000000:ℚ) (18065043832333,18080295062619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036)⟩,⟨powerIntervalFromScaled (1203387929422136613/1000000000000000000:ℚ) (13090422810886,13095454022515), powerIntervalFromScaled (1264371234300831581/1000000000000000000:ℚ) (14066344386206,14073194563491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494)⟩,⟨powerIntervalFromScaled (1630262448470136613/1000000000000000000:ℚ) (20358145705740,20378807617464), powerIntervalFromScaled (1699639410746631581/1000000000000000000:ℚ) (21630393785846,21654219911227)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359)⟩,⟨powerIntervalFromScaled (1452330673055141411/1000000000000000000:ℚ) (17208049651612,17221383003515), powerIntervalFromScaled (303483789081900509/200000000000000000:ℚ) (18341134041267,18357015656964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1217346290517041411/1000000000000000000:ℚ) (13311860085222,13317295166425), powerIntervalFromScaled (255779943077780509/200000000000000000:ℚ) (14302057901973,14309362190439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1648295915181541411/1000000000000000000:ℚ) (20686524790246,20707992802021), powerIntervalFromScaled (343664814689120509/200000000000000000:ℚ) (21977132042390,22001839378467)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177)⟩,⟨powerIntervalFromScaled (366864155698642983/250000000000000000:ℚ) (17469350567516,17483262356512), powerIntervalFromScaled (766569622525020529/500000000000000000:ℚ) (18618164958402,18634685081904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918)⟩,⟨powerIntervalFromScaled (307820424297767983/250000000000000000:ℚ) (13534087504202,13539933190256), powerIntervalFromScaled (646703274662070529/500000000000000000:ℚ) (14538637809158,14546403462889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701)⟩,⟨powerIntervalFromScaled (416581868658242983/250000000000000000:ℚ) (21016506017987,21038791574083), powerIntervalFromScaled (868504321101220529/500000000000000000:ℚ) (22325586607779,22351187400861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324)⟩,⟨powerIntervalFromScaled (1482560386118174201/1000000000000000000:ℚ) (17731492672497,17745990377389), powerIntervalFromScaled (309767743356232233/200000000000000000:ℚ) (18896120473240,18913287160876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1245193958368774201/1000000000000000000:ℚ) (13757089176740,13763352142143), powerIntervalFromScaled (261578306135472233/200000000000000000:ℚ) (14776067839110,14784302049944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1684356953030174201/1000000000000000000:ℚ) (21348075981933,21371190483704), powerIntervalFromScaled (351138586027332233/200000000000000000:ℚ) (22675743839979,22702250293627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324), powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794)⟩,⟨powerIntervalFromScaled (299528354130899523/200000000000000000:ℚ) (17994460412318,18009551447352), powerIntervalFromScaled (391129288464122793/250000000000000000:ℚ) (19174984623666,19192805865744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722)⟩,⟨powerIntervalFromScaled (251816576991719523/200000000000000000:ℚ) (13980849384251,13987536242781), powerIntervalFromScaled (330588614037322793/250000000000000000:ℚ) (15014331892785,15023041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (340476835700519523/200000000000000000:ℚ) (21681221415275,21705176221133), powerIntervalFromScaled (443594188108372793/250000000000000000:ℚ) (23027590235136,23055014510107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385)⟩,⟨powerIntervalFromScaled (1512700586002695951/1000000000000000000:ℚ) (18258238379588,18273930094519), powerIntervalFromScaled (197521793955624217/125000000000000000:ℚ) (19454741592667,19473225313508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1272948289815095951/1000000000000000000:ℚ) (14205352576278,14212469881050), powerIntervalFromScaled (167099390566174217/125000000000000000:ℚ) (15253414036503,15262606688238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1720408981066195951/1000000000000000000:ℚ) (22015929187995,22040735613386), powerIntervalFromScaled (224132490788061717/125000000000000000:ℚ) (23381112424246,23409466638442)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724)⟩,⟨powerIntervalFromScaled (1527736643696119909/1000000000000000000:ℚ) (18522811310512,18539110990671), powerIntervalFromScaled (398952526897625219/250000000000000000:ℚ) (19735375705140,19754529763123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386)⟩,⟨powerIntervalFromScaled (1286789987702019909/1000000000000000000:ℚ) (14430583366279,14438137609809), powerIntervalFromScaled (337803334164175219/250000000000000000:ℚ) (15493298497893,15502980909109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1738431192586619909/1000000000000000000:ℚ) (22352186303547,22377855620924), powerIntervalFromScaled (452935567736950219/250000000000000000:ℚ) (23736297169916,23765593398337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724), powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302)⟩,⟨powerIntervalFromScaled (48210929911447643/31250000000000000:ℚ) (18788164081745,18805078948107), powerIntervalFromScaled (322284844234652781/200000000000000000:ℚ) (20016871424835,20036703612437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (40643993601791393/31250000000000000:ℚ) (14656526527605,14664524141877), powerIntervalFromScaled (273121779076272781/200000000000000000:ℚ) (15733969661988,15744148775893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (54889082710778893/31250000000000000:ℚ) (22689979895683,22716523334488), powerIntervalFromScaled (366084721502092781/200000000000000000:ℚ) (24093131363268,24123381637961)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503)⟩,⟨powerIntervalFromScaled (1557739741708191811/1000000000000000000:ℚ) (19054281707354,19071818916613), powerIntervalFromScaled (1627016493872143821/1000000000000000000:ℚ) (20299213351389,20319731395234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1314401530957891811/1000000000000000000:ℚ) (14883166989614,14891614346146), powerIntervalFromScaled (1379981605526743821/1000000000000000000:ℚ) (15975412067461,15986094765209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1774467179002891811/1000000000000000000:ℚ) (23029297225371,23056725972014), powerIntervalFromScaled (1849103759051443821/1000000000000000000:ℚ) (24451602020934,24482818330951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633)⟩,⟨powerIntervalFromScaled (1572706414445690937/1000000000000000000:ℚ) (19321149335891,19339315980536), powerIntervalFromScaled (102661670570523779/62500000000000000:ℚ) (20582386217480,20603597778390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1328171015085890937/1000000000000000000:ℚ) (15110489833942,15119393243859), powerIntervalFromScaled (87145704615873779/62500000000000000:ℚ) (16217610403025,16228803503770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1792480626569390937/1000000000000000000:ℚ) (23370125677821,23398450875665), powerIntervalFromScaled (116736409406623779/62500000000000000:ℚ) (24811696282168,24843890573523)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633), powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952)⟩,⟨powerIntervalFromScaled (198456199287303871/125000000000000000:ℚ) (19588752247560,19607555355945), powerIntervalFromScaled (1658134732309661673/1000000000000000000:ℚ) (20866374886062,20888287559109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (167739508711978871/125000000000000000:ℚ) (15338480290914,15347846005023), powerIntervalFromScaled (1408657709026161673/1000000000000000000:ℚ) (16460549503959,16472259764897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701)⟩,⟨powerIntervalFromScaled (1602569101950002219/1000000000000000000:ℚ) (19857075851491,19876522387924), powerIntervalFromScaled (836830155337466451/500000000000000000:ℚ) (21151164347693,21173785662250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1355636518582502219/1000000000000000000:ℚ) (15567123736099,15576957944963), powerIntervalFromScaled (711480360786666451/500000000000000000:ℚ) (16704214348745,16716448465175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1828497625006302219/1000000000000000000:ℚ) (24056266096001,24086417454067), powerIntervalFromScaled (952567681034266451/500000000000000000:ℚ) (25536704768792,25570890688517)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783)⟩,⟨powerIntervalFromScaled (1625935469524195371/1000000000000000000:ℚ) (20279598526637,20300068740283), powerIntervalFromScaled (1673003347706749447/1000000000000000000:ℚ) (21139089090177,21161680245992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (28774345489/16446382080:ℚ) (34042999739204,34233962630050)⟩,⟨powerIntervalFromScaled (1377802896958295371/1000000000000000000:ℚ) (15938738825363,15949344694557), powerIntervalFromScaled (1421692102533449447/1000000000000000000:ℚ) (16682557082082,16694744430612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727)⟩,⟨powerIntervalFromScaled (1854971568451795371/1000000000000000000:ℚ) (24564545785057,24596068027973), powerIntervalFromScaled (1906061163301149447/1000000000000000000:ℚ) (25554757047401,25588992936806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132)⟩,⟨powerIntervalFromScaled (1633418240103881761/1000000000000000000:ℚ) (20415492252039,20436294394578), powerIntervalFromScaled (1680707603546554941/1000000000000000000:ℚ) (21280832008041,21303777796408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (34042999739204,34233962630050), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1384685324985181761/1000000000000000000:ℚ) (16054677452961,16065526618535), powerIntervalFromScaled (1428784454065154941/1000000000000000000:ℚ) (16803746944715,16816196512858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1864015740728481761/1000000000000000000:ℚ) (24738946457206,24770942560767), powerIntervalFromScaled (1915353371322754941/1000000000000000000:ℚ) (25736167221547,25770906274986)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036)⟩,⟨powerIntervalFromScaled (65635800745884829/40000000000000000:ℚ) (20551560083264,20572695876371), powerIntervalFromScaled (844203059650794107/500000000000000000:ℚ) (21422764634931,21446066883749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (144465012919/82231910400:ℚ) (34351194146992,34545307432798)⟩,⟨powerIntervalFromScaled (55662461180600829/40000000000000000:ℚ) (16170773120126,16181867111284), powerIntervalFromScaled (717935408838894107/500000000000000000:ℚ) (16925107895791,16937821306280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847)⟩,⟨powerIntervalFromScaled (74922360003828829/40000000000000000:ℚ) (24913714524279,24946187251438), powerIntervalFromScaled (962322514941344107/500000000000000000:ℚ) (25917967120891,25953212254967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036), powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537)⟩,⟨powerIntervalFromScaled (164836578330281549/100000000000000000:ℚ) (20687800238672,20709271396014), powerIntervalFromScaled (1696098871643844681/1000000000000000000:ℚ) (21564885144961,21588545673971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (34351194146992,34545307432798), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (139843148907661549/100000000000000000:ℚ) (16287024047026,16298364385440), powerIntervalFromScaled (1442951170444244681/1000000000000000000:ℚ) (17046638112967,17059616980855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (188210132716071549/100000000000000000:ℚ) (25088848478862,25121800587169), powerIntervalFromScaled (1933936118290044681/1000000000000000000:ℚ) (26100155212670,26135909338601)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537), powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433)⟩,⟨powerIntervalFromScaled (1655830512323596101/1000000000000000000:ℚ) (20824210944082,20846019171324), powerIntervalFromScaled (1703785837355565943/1000000000000000000:ℚ) (21707191719655,21731212340442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337)⟩,⟨powerIntervalFromScaled (1405295182300696101/1000000000000000000:ℚ) (16403428462142,16415016661956), powerIntervalFromScaled (1450025489545965943/1000000000000000000:ℚ) (17168335782152,17181581714811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464)⟩,⟨powerIntervalFromScaled (1891142702629696101/1000000000000000000:ℚ) (25264346820355,25297781061950), powerIntervalFromScaled (1943226615958665943/1000000000000000000:ℚ) (26282729970860,26318995994478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277)⟩,⟨powerIntervalFromScaled (1663289184064217269/1000000000000000000:ℚ) (20960790432687,20982937427498), powerIntervalFromScaled (26741671770748427/15625000000000000:ℚ) (21849682547870,21874065063869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1412152587919117269/1000000000000000000:ℚ) (16519984602177,16531822170011), powerIntervalFromScaled (22767089879248427/15625000000000000:ℚ) (17290199097413,17303713694542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1900183107306117269/1000000000000000000:ℚ) (25440208054876,25474127176494), powerIntervalFromScaled (61016140700199979/31250000000000000:ℚ) (26465689876110,26502470697857)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379)⟩,⟨powerIntervalFromScaled (1670741776981932833/1000000000000000000:ℚ) (21097536945004,21120024397060), powerIntervalFromScaled (1719142316560195739/1000000000000000000:ℚ) (21992355825727,22017102032227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956)⟩,⟨powerIntervalFromScaled (1419003684764632833/1000000000000000000:ℚ) (16636690711979,16648779146938), powerIntervalFromScaled (1464155936017895739/1000000000000000000:ℚ) (17412226260895,17426011114521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322)⟩,⟨powerIntervalFromScaled (1909222522091132833/1000000000000000000:ℚ) (25616430695219,25650837438186), powerIntervalFromScaled (1961805757254495739/1000000000000000000:ℚ) (26649033415677,26686331930604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807)⟩,⟨powerIntervalFromScaled (1678188269634578687/1000000000000000000:ℚ) (21234448728785,21257278319779), powerIntervalFromScaled (1726811784158643657/1000000000000000000:ℚ) (22135209756537,22160321440683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1425848451769378687/1000000000000000000:ℚ) (16753545044443,16765885838118), powerIntervalFromScaled (1471212018284943657/1000000000000000000:ℚ) (17534415482719,17548472177204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1918260927981778687/1000000000000000000:ℚ) (25793013260761,25827910360994), powerIntervalFromScaled (1971094360225543657/1000000000000000000:ℚ) (26832759083330,26870578181099)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388)⟩,⟨powerIntervalFromScaled (210703580085015213/125000000000000000:ℚ) (21371524038957,21394697442599), powerIntervalFromScaled (867237686668015417/500000000000000000:ℚ) (22278242550740,22303721491541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823)⟩,⟨powerIntervalFromScaled (179085858495490213/125000000000000000:ℚ) (16870545860423,16883140496901), powerIntervalFromScaled (739130988339765417/500000000000000000:ℚ) (17656764980920,17671095092963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466)⟩,⟨powerIntervalFromScaled (240912288258790213/125000000000000000:ℚ) (25969954277397,26005344465407), powerIntervalFromScaled (990191145571915417/500000000000000000:ℚ) (27016865379310,27055207944186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707)⟩,⟨powerIntervalFromScaled (1693062868876070353/1000000000000000000:ℚ) (21508761137555,21532280019581), powerIntervalFromScaled (348426612282058213/200000000000000000:ℚ) (22421452425834,22447300394163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1439518912477470353/1000000000000000000:ℚ) (16987691428665,17000541384533), powerIntervalFromScaled (297061157782338213/200000000000000000:ℚ) (17779272981349,17793878079991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1936334637543870353/1000000000000000000:ℚ) (26147252277480,26183138278367), powerIntervalFromScaled (397933905986778213/200000000000000000:ℚ) (27201350810246,27240219721100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707), powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112)⟩,⟨powerIntervalFromScaled (850245466538904351/500000000000000000:ℚ) (21646158293642,21670024311820), powerIntervalFromScaled (874892412901938249/500000000000000000:ℚ) (22564837606309,22591056364910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018)⟩,⟨powerIntervalFromScaled (723172282267704351/500000000000000000:ℚ) (17104980025700,17118086770048), powerIntervalFromScaled (746171716397238249/500000000000000000:ℚ) (17901937717593,17916819364223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269)⟩,⟨powerIntervalFromScaled (972684951841354351/500000000000000000:ℚ) (26324905799736,26361290333192), powerIntervalFromScaled (999478028309788249/500000000000000000:ℚ) (27386213889092,27425612019399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709)⟩,⟨powerIntervalFromScaled (1707912812238758111/1000000000000000000:ℚ) (21783713783261,21807928587394), powerIntervalFromScaled (878715322021403279/500000000000000000:ℚ) (22708396323581,22734987627073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1453163803460058111/1000000000000000000:ℚ) (17222409935784,17235774930215), powerIntervalFromScaled (749687443121703279/500000000000000000:ℚ) (18024757430903,18039917179260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1954404085860358111/1000000000000000000:ℚ) (26502913389212,26539799169520), powerIntervalFromScaled (1004120925661803279/500000000000000000:ℚ) (27571453135066,27611383352901)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368)⟩,⟨powerIntervalFromScaled (343065697081722247/200000000000000000:ℚ) (21921425889352,21945991121286), powerIntervalFromScaled (441267623438894103/250000000000000000:ℚ) (22852126815927,22879092410807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560)⟩,⟨powerIntervalFromScaled (291995321733702247/200000000000000000:ℚ) (17339979450802,17353604149434), powerIntervalFromScaled (376600031818694103/250000000000000000:ℚ) (18147730370101,18163169766280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472)⟩,⟨powerIntervalFromScaled (392687433108422247/200000000000000000:ℚ) (26681273597203,26718663333238), powerIntervalFromScaled (504381723566494103/250000000000000000:ℚ) (27757067073569,27797532241610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721)⟩,⟨powerIntervalFromScaled (1722737931733293717/1000000000000000000:ℚ) (22059292901702,22084210195332), powerIntervalFromScaled (1772704352672505893/1000000000000000000:ℚ) (22996027328420,23023368953070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1466782959672893717/1000000000000000000:ℚ) (17457686870201,17471572719674), powerIntervalFromScaled (1513419134005605893/1000000000000000000:ℚ) (18270854791518,18286575373975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1972469124284693717/1000000000000000000:ℚ) (26859984981192,26897881376418), powerIntervalFromScaled (2026811165763805893/1000000000000000000:ℚ) (27943054236141,27984057211663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165)⟩,⟨powerIntervalFromScaled (1730141130453723729/1000000000000000000:ℚ) (22197313116876,22222584098149), powerIntervalFromScaled (1780332198625250117/1000000000000000000:ℚ) (23140096112881,23167815497571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437)⟩,⟨powerIntervalFromScaled (1473582836078923729/1000000000000000000:ℚ) (17575530500904,17589678940390), powerIntervalFromScaled (1520431884652450117/1000000000000000000:ℚ) (18394128958909,18410132258463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214)⟩,⟨powerIntervalFromScaled (1981499943735123729/1000000000000000000:ℚ) (27039046104779,27077451857252), powerIntervalFromScaled (2036094646230150117/1000000000000000000:ℚ) (28129413160386,28170956795261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860)⟩,⟨powerIntervalFromScaled (86876903045255491/50000000000000000:ℚ) (22335484838152,22361111125076), powerIntervalFromScaled (1787954009545020717/1000000000000000000:ℚ) (23284331427793,23312430294685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (74018810879270491/50000000000000000:ℚ) (17693508657244,17707921118444), powerIntervalFromScaled (1527438357530520717/1000000000000000000:ℚ) (18517551143379,18533838683220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (99526480281505491/50000000000000000:ℚ) (27218455537623,27257373339990), powerIntervalFromScaled (2045377316173320717/1000000000000000000:ℚ) (28316142389913,28358229530611)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860), powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731)⟩,⟨powerIntervalFromScaled (872464351257987151/500000000000000000:ℚ) (22473806375460,22499789578109), powerIntervalFromScaled (1795569763462334767/1000000000000000000:ℚ) (23428731538256,23457211601410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635)⟩,⟨powerIntervalFromScaled (743581541991587151/500000000000000000:ℚ) (17811619660874,17826297568034), powerIntervalFromScaled (1534438531052734767/1000000000000000000:ℚ) (18641119623309,18657692919001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471)⟩,⟨powerIntervalFromScaled (43807825870193139/25000000000000000:ℚ) (22612276045329,22638617765848), powerIntervalFromScaled (225397429813329771/125000000000000000:ℚ) (23573294715936,23602157681314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (37348585378863139/25000000000000000:ℚ) (17929861840709,17944806610618), powerIntervalFromScaled (192679047966204771/125000000000000000:ℚ) (18764832684292,18781693243779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471), powerIntervalFromScaled (256532313121/137053184000:ℚ) (39466985438657,39715175399538)⟩,⟨powerIntervalFromScaled (879845518697016257/500000000000000000:ℚ) (22750892170826,22777594003438), powerIntervalFromScaled (905391506452213441/500000000000000000:ℚ) (23718019238984,23747266804455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168)⟩,⟨powerIntervalFromScaled (750358595536316257/500000000000000000:ℚ) (18048233532847,18063446574847), powerIntervalFromScaled (774209947083713441/500000000000000000:ℚ) (18888688619048,18905837942658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (39466985438657,39715175399538), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159)⟩,⟨powerIntervalFromScaled (441765672494783271/250000000000000000:ℚ) (22889653081485,22916716612495), powerIntervalFromScaled (14547043719834469/8000000000000000:ℚ) (23862903391995,23892537247339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (376871097950083271/250000000000000000:ℚ) (18166733080495,18182215796487), powerIntervalFromScaled (12443208328544869/8000000000000000:ℚ) (19012685727365,19030125307815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159), powerIntervalFromScaled (772563366733/411159552000:ℚ) (39800906327854,40052737009330)⟩,⟨powerIntervalFromScaled (1774427972357995883/1000000000000000000:ℚ) (23028557113261,23055983921067), powerIntervalFromScaled (1825971773150875177/1000000000000000000:ℚ) (24007945465947,24037967292863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105)⟩,⟨powerIntervalFromScaled (1514244997489695883/1000000000000000000:ℚ) (18285358833904,18301112618354), powerIntervalFromScaled (1562375803228375177/1000000000000000000:ℚ) (19136822316029,19154553638430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (772563366733/411159552000:ℚ) (39800906327854,40052737009330), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813)⟩,⟨powerIntervalFromScaled (890893432207765417/500000000000000000:ℚ) (23167602608480,23195394263573), powerIntervalFromScaled (229194614491715721/125000000000000000:ℚ) (24153143758142,24183555230248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (760499494190615417/500000000000000000:ℚ) (18404109150301,18420135390244), powerIntervalFromScaled (196168019942340721/125000000000000000:ℚ) (19261096698752,19279121240613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813), powerIntervalFromScaled (775529794103/411159552000:ℚ) (40136356483544,40391857580145)⟩,⟨powerIntervalFromScaled (894569673062643509/500000000000000000:ℚ) (23306787915765,23334945980740), powerIntervalFromScaled (1841135871937126619/1000000000000000000:ℚ) (24298496572156,24329299354996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600)⟩,⟨powerIntervalFromScaled (763873172401693509/500000000000000000:ℚ) (18522982393820,18539282468870), powerIntervalFromScaled (1576306088982626619/1000000000000000000:ℚ) (19385507196102,19403826427340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (775529794103/411159552000:ℚ) (40136356483544,40391857580145), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631)⟩,⟨powerIntervalFromScaled (898242698774575261/500000000000000000:ℚ) (23446111389993,23474637419551), powerIntervalFromScaled (369741723972794527/200000000000000000:ℚ) (24444002217780,24475197968832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (767243523585675261/500000000000000000:ℚ) (18641976935432,18658552217786), powerIntervalFromScaled (316652314127234527/200000000000000000:ℚ) (19510052135453,19528667518390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631), powerIntervalFromScaled (259498740491/137053184000:ℚ) (40473337019669,40732538307349)⟩,⟨powerIntervalFromScaled (901912499418290297/500000000000000000:ℚ) (23585571392237,23614466933196), powerIntervalFromScaled (371255027702031943/200000000000000000:ℚ) (24589659010973,24621249379650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918)⟩,⟨powerIntervalFromScaled (770610537993340297/500000000000000000:ℚ) (18761091152886,18777943007329), powerIntervalFromScaled (318042116733411943/200000000000000000:ℚ) (19634729850906,19653642840282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (259498740491/137053184000:ℚ) (40473337019669,40732538307349), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147)⟩,⟨powerIntervalFromScaled (56598691569492787/31250000000000000:ℚ) (23725166289716,23754432881013), powerIntervalFromScaled (1863835406763495369/1000000000000000000:ℚ) (24735465273798,24767451901455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (12093346967470853/7812500000000000:ℚ) (18880323430633,18897453214548), powerIntervalFromScaled (1597153107333695369/1000000000000000000:ℚ) (19759538683231,19778750726204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147), powerIntervalFromScaled (781462648843/411159552000:ℚ) (40811849046727,41074780382649)⟩,⟨powerIntervalFromScaled (113655298252071309/62500000000000000:ℚ) (23864894455738,23894533628438), powerIntervalFromScaled (1871389403603283797/1000000000000000000:ℚ) (24881419334379,24913803854319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462)⟩,⟨powerIntervalFromScaled (97166814712021309/62500000000000000:ℚ) (18999672159782,19017081223154), powerIntervalFromScaled (1604089120984583797/1000000000000000000:ℚ) (19884476979801,19903989515955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (781462648843/411159552000:ℚ) (40811849046727,41074780382649), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (912902452336237231/500000000000000000:ℚ) (24004754269652,24034767546952), powerIntervalFromScaled (1878937108100000351/1000000000000000000:ℚ) (25027519526859,25060303564334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (780691463705487231/500000000000000000:ℚ) (19119135738021,19136825423444), powerIntervalFromScaled (1611018604058100351/1000000000000000000:ℚ) (20009543094543,20029357555895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T4Pack4Fast.wy smallRowParametersB9T4Pack4Fast.wz smallRowParametersB9T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)]⟩,(5180327273129/8000000000000:ℚ),(4187575273129/8000000000000:ℚ),(45787/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369), powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668)⟩,⟨powerIntervalFromScaled (117013027623590771/250000000000000000:ℚ) (3309356986514,3314575674033), powerIntervalFromScaled (356209790039947427/500000000000000000:ℚ) (6102277336994,6106573598563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059), powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102)⟩,⟨powerIntervalFromScaled (112473019637740771/250000000000000000:ℚ) (3123995006991,3129178387845), powerIntervalFromScaled (350712767832547427/500000000000000000:ℚ) (5965591666414,5969984400843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668), powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791)⟩,⟨powerIntervalFromScaled (315437186165279513/500000000000000000:ℚ) (5112020716440,5116910651926), powerIntervalFromScaled (187842691642610317/250000000000000000:ℚ) (6594270484112,6598184081942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260)⟩,⟨powerIntervalFromScaled (305128732641829513/500000000000000000:ℚ) (4870503698742,4875498821314), powerIntervalFromScaled (183337614890185317/250000000000000000:ℚ) (6365169917210,6369268455287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (670068057961794803/1000000000000000000:ℚ) (5581117428178,5585757266583), powerIntervalFromScaled (789327545826696209/1000000000000000000:ℚ) (7085047486784,7088527247931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (768829369560296209/1000000000000000000:ℚ) (6818636347319,6822357838930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (597814925480194803/1000000000000000000:ℚ) (4726530235309,4731579998626), powerIntervalFromScaled (726817372560396209/1000000000000000000:ℚ) (6282741342136,6286903569883)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963)⟩,⟨powerIntervalFromScaled (179359301308941113/250000000000000000:ℚ) (6164981702542,6169232242668), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856)⟩,⟨powerIntervalFromScaled (173672505311616113/250000000000000000:ℚ) (5882332043182,5886781363203), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077)⟩,⟨powerIntervalFromScaled (722313520245318721/1000000000000000000:ℚ) (6226112323188,6230317415098), powerIntervalFromScaled (195740821221387687/250000000000000000:ℚ) (7001990021246,7005546700965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666)⟩,⟨powerIntervalFromScaled (699301885286418721/1000000000000000000:ℚ) (5939301031815,5943711813956), powerIntervalFromScaled (190073437770662687/250000000000000000:ℚ) (6708648504702,6712465505163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (641311372939718721/1000000000000000000:ℚ) (5235673647411,5240503388417), powerIntervalFromScaled (176614780664137687/250000000000000000:ℚ) (6028052265569,6032401462469)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2040730963712,2055526553910)⟩,⟨powerIntervalFromScaled (147532965400638619/200000000000000000:ℚ) (6419789006244,6423844503639), powerIntervalFromScaled (769426354748120011/1000000000000000000:ℚ) (6826349903766,6830064601988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970)⟩,⟨powerIntervalFromScaled (142921646259438619/200000000000000000:ℚ) (6129603808625,6133880257092), powerIntervalFromScaled (746477753727620011/1000000000000000000:ℚ) (6531812431445,6535777588685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355)⟩,⟨powerIntervalFromScaled (130918138391738619/200000000000000000:ℚ) (5394333369969,5399079795916), powerIntervalFromScaled (688598370027220011/1000000000000000000:ℚ) (5807348088094,5811846933774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2040730963712,2055526553910), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508)⟩,⟨powerIntervalFromScaled (184113090205984051/250000000000000000:ℚ) (6404424633813,6408492305694), powerIntervalFromScaled (768186794462096449/1000000000000000000:ℚ) (6810336786119,6814065573342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106)⟩,⟨powerIntervalFromScaled (178352491491034051/250000000000000000:ℚ) (6114638088884,6118925409805), powerIntervalFromScaled (745185954452296449/1000000000000000000:ℚ) (6515354063626,6519332666103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (162838599402809051/250000000000000000:ℚ) (5355529806919,5360297230853), powerIntervalFromScaled (685266150921996449/1000000000000000000:ℚ) (5766458618258,5770983890995)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508), powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913)⟩,⟨powerIntervalFromScaled (717488301426940109/1000000000000000000:ℚ) (6165621275445,6169871344526), powerIntervalFromScaled (97248254554465071/125000000000000000:ℚ) (6937248265015,6940863929434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148)⟩,⟨powerIntervalFromScaled (694654581603440109/1000000000000000000:ℚ) (5881894934610,5886344547295), powerIntervalFromScaled (94374024273477571/125000000000000000:ℚ) (6640616889957,6644491683799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235)⟩,⟨powerIntervalFromScaled (707794292721078621/1000000000000000000:ℚ) (6044654265877,6048991735099), powerIntervalFromScaled (768280614300862577/1000000000000000000:ℚ) (6811548374534,6815276097624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592)⟩,⟨powerIntervalFromScaled (685414013385378621/1000000000000000000:ℚ) (5768271109007,5772795219046), powerIntervalFromScaled (745481424738262577/1000000000000000000:ℚ) (6519117400122,6523092933454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685)⟩,⟨powerIntervalFromScaled (615101087176078621/1000000000000000000:ℚ) (4926914559538,4931886610123), powerIntervalFromScaled (679371431659362577/1000000000000000000:ℚ) (5694347125068,5698917995830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235), powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433)⟩,⟨powerIntervalFromScaled (69325695802461873/100000000000000000:ℚ) (5864664924515,5869126036588), powerIntervalFromScaled (75377688031633903/100000000000000000:ℚ) (6625052170300,6628940047378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801)⟩,⟨powerIntervalFromScaled (67157985728781873/100000000000000000:ℚ) (5599468714926,5604097596056), powerIntervalFromScaled (73141787349863903/100000000000000000:ℚ) (6340751228305,6344868793169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (59707814513221873/100000000000000000:ℚ) (4718047458489,4723100248154), powerIntervalFromScaled (66112608668873903/100000000000000000:ℚ) (5472960675006,5477663337083)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (157878900694844511/250000000000000000:ℚ) (5119590983067,5124477354712), powerIntervalFromScaled (750289720700815623/1000000000000000000:ℚ) (6580455180516,6584380255769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (153003109614144511/250000000000000000:ℚ) (4890919326160,4895906205651), powerIntervalFromScaled (728621688751615623/1000000000000000000:ℚ) (6305472892867,6309617709653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (360736181571512769/500000000000000000:ℚ) (6215553892238,6219766895219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (350979054643962769/500000000000000000:ℚ) (5972190595179,5976578773717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (527096249/401523000:ℚ) (18147345214434,18196794720991)⟩,⟨powerIntervalFromScaled (185566675660178621/1000000000000000000:ℚ) (859966863396,862978512031), powerIntervalFromScaled (638575146634015623/1000000000000000000:ℚ) (5203166517798,5208012490376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (573742208770815623/1000000000000000000:ℚ) (4451863340871,4456999851860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (18147345214434,18196794720991), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (109977411243866113/250000000000000000:ℚ) (3023540287031,3028698041009), powerIntervalFromScaled (122619167809277571/125000000000000000:ℚ) (9723773030654,9724161149377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (93885377223541113/250000000000000000:ℚ) (2401252507207,2406138654244), powerIntervalFromScaled (110545254264152571/125000000000000000:ℚ) (8361039361664,8363172215133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (137500768332516113/250000000000000000:ℚ) (4186107480080,4191304947565), powerIntervalFromScaled (134984074888490071/125000000000000000:ℚ) (11182575766352,11184359435899)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642)⟩,⟨powerIntervalFromScaled (783240970124494803/1000000000000000000:ℚ) (7005607571850,7009160930490), powerIntervalFromScaled (1093387394083496209/1000000000000000000:ℚ) (11386719866515,11388830093029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164)⟩,⟨powerIntervalFromScaled (687430812291494803/1000000000000000000:ℚ) (5793010747705,5797518906497), powerIntervalFromScaled (978936969435696209/1000000000000000000:ℚ) (9694672562582,9695100924880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642), powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992)⟩,⟨powerIntervalFromScaled (462921184018179513/500000000000000000:ℚ) (8938346071292,8939775639889), powerIntervalFromScaled (315095117264810317/250000000000000000:ℚ) (14001811916325,14008538750014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677)⟩,⟨powerIntervalFromScaled (406183293884679513/500000000000000000:ℚ) (7388273170599,7391460469775), powerIntervalFromScaled (281682672556935317/250000000000000000:ℚ) (11895281546477,11898227838874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (508060481214979513/500000000000000000:ℚ) (10235343349028,10235683096680), powerIntervalFromScaled (335586389012185317/250000000000000000:ℚ) (15345621392849,15355001665859)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992), powerIntervalFromScaled (10309053917/6424368000:ℚ) (28170891944489,28304434458156)⟩,⟨powerIntervalFromScaled (558941825600261281/500000000000000000:ℚ) (11759668015329,11762388266936), powerIntervalFromScaled (650885312154897427/500000000000000000:ℚ) (14675590618543,14683625871390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677), powerIntervalFromScaled (9475456273/6046464000:ℚ) (26746445005276,26866868686922)⟩,⟨powerIntervalFromScaled (492713456611061281/500000000000000000:ℚ) (9788433509616,9788731765116), powerIntervalFromScaled (579007023593197427/500000000000000000:ℚ) (12378689181902,12382459025824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (28170891944489,28304434458156), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635)⟩,⟨powerIntervalFromScaled (1193016139277282697/1000000000000000000:ℚ) (12926637043149,12931372973360), powerIntervalFromScaled (138373765650228327/100000000000000000:ℚ) (16038697824972,16049513386082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9475456273/6046464000:ℚ) (26746445005276,26866868686922), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538)⟩,⟨powerIntervalFromScaled (1050571445355982697/1000000000000000000:ℚ) (10743962853474,10745063045435), powerIntervalFromScaled (122953385529258327/100000000000000000:ℚ) (13506151722491,13511945503758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804)⟩,⟨powerIntervalFromScaled (6342379127592019/5000000000000000:ℚ) (14132814124207,14139791790367), powerIntervalFromScaled (1466097909959569573/1000000000000000000:ℚ) (17445828524007,17459688012494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538), powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300)⟩,⟨powerIntervalFromScaled (5578546691294019/5000000000000000:ℚ) (11726413110130,11729078272715), powerIntervalFromScaled (1301104742509169573/1000000000000000000:ℚ) (14664672820215,14672686513523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (6696898906895519/5000000000000000:ℚ) (15296330420944,15305610299034), powerIntervalFromScaled (1532007424791469573/1000000000000000000:ℚ) (18598176138668,18614649993031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804), powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789)⟩,⟨powerIntervalFromScaled (336062866058690771/250000000000000000:ℚ) (15377323600490,15386768563627), powerIntervalFromScaled (1548838451403165429/1000000000000000000:ℚ) (18896115763916,18913282440547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126)⟩,⟨powerIntervalFromScaled (295206936687515771/250000000000000000:ℚ) (12734990270254,12739384459022), powerIntervalFromScaled (1372712091436865429/1000000000000000000:ℚ) (15853150294866,15863577330369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (352380704692940771/250000000000000000:ℚ) (16475255619076,16486997351220), powerIntervalFromScaled (1608749016145865429/1000000000000000000:ℚ) (19968553670750,19988269055001)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789), powerIntervalFromScaled (22076840893/12848736000:ℚ) (32720323051277,32897913024071)⟩,⟨powerIntervalFromScaled (1448756175142743383/1000000000000000000:ℚ) (17146480186709,17159678066265), powerIntervalFromScaled (195405300218809049/125000000000000000:ℚ) (19152263631656,19170031324452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126), powerIntervalFromScaled (114739291183/68526592000:ℚ) (30919903738253,31079688935377)⟩,⟨powerIntervalFromScaled (1274338221479443383/1000000000000000000:ℚ) (14227919363864,14235080218483), powerIntervalFromScaled (172677499110134049/125000000000000000:ℚ) (15999638238244,16010371754619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (32720323051277,32897913024071), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327)⟩,⟨powerIntervalFromScaled (185949073247787153/125000000000000000:ℚ) (17819102489644,17833797251729), powerIntervalFromScaled (1604155784465614823/1000000000000000000:ℚ) (19885678981457,19905194414050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114739291183/68526592000:ℚ) (30919903738253,31079688935377), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016)⟩,⟨powerIntervalFromScaled (163443831834987153/125000000000000000:ℚ) (14770466586735,14778689680587), powerIntervalFromScaled (1416550752534514823/1000000000000000000:ℚ) (16594876341954,16606874759278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327), powerIntervalFromScaled (22493621767/12848736000:ℚ) (34088333588456,34279759082009)⟩,⟨powerIntervalFromScaled (190813020211569023/125000000000000000:ℚ) (18501079963615,18517329502261), powerIntervalFromScaled (1645155442456904101/1000000000000000000:ℚ) (20629220582162,20650547383993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389)⟩,⟨powerIntervalFromScaled (167594178253631523/125000000000000000:ℚ) (15319154139949,15328480476769), powerIntervalFromScaled (1451681011294904101/1000000000000000000:ℚ) (17196854329732,17210163024910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (197443821045844023/125000000000000000:ℚ) (19443571866763,19462029026287), powerIntervalFromScaled (1695454248097304101/1000000000000000000:ℚ) (21552964714756,21576595141230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (34088333588456,34279759082009), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089)⟩,⟨powerIntervalFromScaled (1565489678893741411/1000000000000000000:ℚ) (19192324425406,19210186560180), powerIntervalFromScaled (1686240030506131581/1000000000000000000:ℚ) (21382800034441,21406001776659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227)⟩,⟨powerIntervalFromScaled (1373945124036941411/1000000000000000000:ℚ) (15873867282681,15884337544997), powerIntervalFromScaled (1486809223719931581/1000000000000000000:ℚ) (17805455408334,17820119434012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1615278598746041411/1000000000000000000:ℚ) (20086550726263,20106551650288), powerIntervalFromScaled (1733170417769231581/1000000000000000000:ℚ) (22253866601625,22279282860676)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089), powerIntervalFromScaled (22910402641/12848736000:ℚ) (35486843555491,35692674798864)⟩,⟨powerIntervalFromScaled (1604547944637274201/1000000000000000000:ℚ) (19892750436617,19912282911251), powerIntervalFromScaled (863704118509370529/500000000000000000:ℚ) (22146331583920,22171471777611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105)⟩,⟨powerIntervalFromScaled (1407124369329274201/1000000000000000000:ℚ) (16434494145313,16446148693715), powerIntervalFromScaled (760966939871420529/500000000000000000:ℚ) (18420565555682,18436629639093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1650998440010174201/1000000000000000000:ℚ) (20735877511027,20757467320583), powerIntervalFromScaled (885443785210120529/500000000000000000:ℚ) (22961754851466,22989006800733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (35486843555491,35692674798864), powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709)⟩,⟨powerIntervalFromScaled (1643677795171595951/1000000000000000000:ℚ) (20602275142024,20623535623139), powerIntervalFromScaled (442164695661997793/250000000000000000:ℚ) (22919731969941,22946874064457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105), powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868)⟩,⟨powerIntervalFromScaled (1440289813380595951/1000000000000000000:ℚ) (17000925567626,17013804440145), powerIntervalFromScaled (389263375815972793/250000000000000000:ℚ) (19042073369604,19059581911523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1686708713344195951/1000000000000000000:ℚ) (21391445312379,21414668787476), powerIntervalFromScaled (452151049593772793/250000000000000000:ℚ) (23676519940143,23705657093211)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795)⟩,⟨powerIntervalFromScaled (13147485115447067/7812500000000000:ℚ) (21320818121127,21343864197053), powerIntervalFromScaled (452497604749400219/250000000000000000:ℚ) (23702920286328,23732127667723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021)⟩,⟨powerIntervalFromScaled (23022502145603509/15625000000000000:ℚ) (17573054950191,17587197861781), powerIntervalFromScaled (398041662705050219/250000000000000000:ℚ) (19669869928506,19688867002323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (3364078261840673/1953125000000000:ℚ) (22053149447534,22078051026741), powerIntervalFromScaled (461579706771375219/250000000000000000:ℚ) (24398054520676,24429126046201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795), powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750)⟩,⟨powerIntervalFromScaled (1722147734667590937/1000000000000000000:ℚ) (22048301251574,22073190431245), powerIntervalFromScaled (1851401927396843821/1000000000000000000:ℚ) (24495817852975,24527153842528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081)⟩,⟨powerIntervalFromScaled (1506574050793890937/1000000000000000000:ℚ) (18150778117587,18166224459694), powerIntervalFromScaled (1627271910329943821/1000000000000000000:ℚ) (20303848662859,20324378013742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1758095190467390937/1000000000000000000:ℚ) (22720887352466,22747511132569), powerIntervalFromScaled (1884030013862743821/1000000000000000000:ℚ) (25126253321075,25159308041989)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750), powerIntervalFromScaled (47279538341/25697472000:ℚ) (38007944944765,38240381524574)⟩,⟨powerIntervalFromScaled (222275959693491371/125000000000000000:ℚ) (23099941575517,23127555542419), powerIntervalFromScaled (1855713195171861673/1000000000000000000:ℚ) (24578832211326,24610393205162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081), powerIntervalFromScaled (245230268271/137053184000:ℚ) (35758560449932,35967220409138)⟩,⟨powerIntervalFromScaled (194551542063666371/125000000000000000:ℚ) (19030669077254,19048150849987), powerIntervalFromScaled (1628397083628261673/1000000000000000000:ℚ) (20324272304844,20344851493682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (38007944944765,38240381524574), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291)⟩,⟨powerIntervalFromScaled (1798077360975302219/1000000000000000000:ℚ) (23476338383968,23504944402077), powerIntervalFromScaled (938145566566966451/500000000000000000:ℚ) (24976271217970,25008914975323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (245230268271/137053184000:ℚ) (35758560449932,35967220409138), powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904)⟩,⟨powerIntervalFromScaled (1573138911492002219/1000000000000000000:ℚ) (19328878328355,19347063281553), powerIntervalFromScaled (822883457647616451/500000000000000000:ℚ) (20640374232647,20661728501655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1828497625006302219/1000000000000000000:ℚ) (24056266096001,24086417454067), powerIntervalFromScaled (952567681034266451/500000000000000000:ℚ) (25536704768792,25570890688517)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38745554056462,38985922961765)⟩,⟨powerIntervalFromScaled (1817964005318981761/1000000000000000000:ℚ) (23854954325010,23884566953865), powerIntervalFromScaled (1896888135704949447/1000000000000000000:ℚ) (25376067466851,25409809539552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999)⟩,⟨powerIntervalFromScaled (1589860897894881761/1000000000000000000:ℚ) (19628449934766,19647347906802), powerIntervalFromScaled (1663133776028349447/1000000000000000000:ℚ) (20957941832890,20980081749093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1846500858743581761/1000000000000000000:ℚ) (24401553428108,24432634409028), powerIntervalFromScaled (1923809041117849447/1000000000000000000:ℚ) (25901593861123,25936793341612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38745554056462,38985922961765), powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810)⟩,⟨powerIntervalFromScaled (183786748002361549/100000000000000000:ℚ) (24235780380609,24266414169395), powerIntervalFromScaled (958752031139494107/500000000000000000:ℚ) (25778211902355,25813067833680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975)⟩,⟨powerIntervalFromScaled (160657814308881549/100000000000000000:ℚ) (19929371653032,19948992441438), powerIntervalFromScaled (840248750797744107/500000000000000000:ℚ) (21276962627152,21299898716581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (186450037346201549/100000000000000000:ℚ) (24748302610468,24780324185278), powerIntervalFromScaled (971240338948944107/500000000000000000:ℚ) (26268056285772,26304281100512)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810), powerIntervalFromScaled (48113100089/25697472000:ℚ) (39490873238817,39739323215242)⟩,⟨powerIntervalFromScaled (1857787656009517269/1000000000000000000:ℚ) (24618807649135,24650477136629), powerIntervalFromScaled (1938138773836465943/1000000000000000000:ℚ) (26182695583349,26218680907943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975), powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354)⟩,⟨powerIntervalFromScaled (1623290496012017269/1000000000000000000:ℚ) (20231631363890,20251984725338), powerIntervalFromScaled (1697857929447665943/1000000000000000000:ℚ) (21597424259330,21621167006986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1882496014637317269/1000000000000000000:ℚ) (25096501608484,25129474705112), powerIntervalFromScaled (1961150106218465943/1000000000000000000:ℚ) (26636079755034,26673341634292)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (39490873238817,39739323215242), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921)⟩,⟨powerIntervalFromScaled (1877724405643778687/1000000000000000000:ℚ) (25004027342370,25036747056889), powerIntervalFromScaled (1958792132914395739/1000000000000000000:ℚ) (26589509680296,26626639924106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665)⟩,⟨powerIntervalFromScaled (1639997807141278687/1000000000000000000:ℚ) (20535217069277,20556312719579), powerIntervalFromScaled (1715214898688795739/1000000000000000000:ℚ) (21919314492745,21943874342572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1900487629309978687/1000000000000000000:ℚ) (25446138496013,25480073999276), powerIntervalFromScaled (1979817161569895739/1000000000000000000:ℚ) (27005652088423,27043962719223)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921), powerIntervalFromScaled (48529880963/25697472000:ℚ) (40243915247629,40500595971801)⟩,⟨powerIntervalFromScaled (1897677602714270353/1000000000000000000:ℚ) (25391430782663,25425215242015), powerIntervalFromScaled (989732001788665417/500000000000000000:ℚ) (26998645472473,27036936152673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483)⟩,⟨powerIntervalFromScaled (1656699928464570353/1000000000000000000:ℚ) (20840116889468,20861964503563), powerIntervalFromScaled (866284125022765417/500000000000000000:ℚ) (22242621207348,22268008562202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1918475066057470353/1000000000000000000:ℚ) (25797201453038,25832110204632), powerIntervalFromScaled (999240840545765417/500000000000000000:ℚ) (27376761210361,27416132236452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (40243915247629,40500595971801), powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972)⟩,⟨powerIntervalFromScaled (1917647122403958111/1000000000000000000:ℚ) (25781009400184,25815873111614), powerIntervalFromScaled (1000077125694938249/500000000000000000:ℚ) (27410094345297,27449560970221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483), powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465)⟩,⟨powerIntervalFromScaled (1673396713454758111/1000000000000000000:ℚ) (21146319060324,21168928272275), powerIntervalFromScaled (874958912919588249/500000000000000000:ℚ) (22567332397043,22593557618667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1936458174967758111/1000000000000000000:ℚ) (26149678763415,26185571561916), powerIntervalFromScaled (1008571751772188249/500000000000000000:ℚ) (27749395148008,27789838169838)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972), powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708)⟩,⟨powerIntervalFromScaled (1937632841265393717/1000000000000000000:ℚ) (26172754730257,26208712190405), powerIntervalFromScaled (505215685847394103/250000000000000000:ℚ) (27823847787743,27864505856818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388)⟩,⟨powerIntervalFromScaled (1690088017043393717/1000000000000000000:ℚ) (21453811930612,21477192333605), powerIntervalFromScaled (441815867489394103/250000000000000000:ℚ) (22893436167089,22920509576091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1954436807612293717/1000000000000000000:ℚ) (26503558812681,26540446413540), powerIntervalFromScaled (508950617320544103/250000000000000000:ℚ) (28123542029107,28165068603802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514)⟩,⟨powerIntervalFromScaled (97881731859820491/50000000000000000:ℚ) (26566658410805,26603724105658), powerIntervalFromScaled (2041589348060150117/1000000000000000000:ℚ) (28239897389842,28281762393523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186)⟩,⟨powerIntervalFromScaled (85338684779755491/50000000000000000:ℚ) (21762583959436,21786745105775), powerIntervalFromScaled (1784605027827350117/1000000000000000000:ℚ) (23220920731588,23248852607413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (98620540851060491/50000000000000000:ℚ) (26858830085953,26896723201497), powerIntervalFromScaled (2054458420223050117/1000000000000000000:ℚ) (28499190079909,28541811721245)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164)⟩,⟨powerIntervalFromScaled (49441309735378139/25000000000000000:ℚ) (26962712179859,27000900584703), powerIntervalFromScaled (2062333935305634767/1000000000000000000:ℚ) (28658234840271,28701322259976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186), powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983)⟩,⟨powerIntervalFromScaled (43086340172075639/25000000000000000:ℚ) (22072623713748,22097575114854), powerIntervalFromScaled (1801942346387534767/1000000000000000000:ℚ) (23549774411065,23578574991979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (49759501441425639/25000000000000000:ℚ) (27215481165858,27254390465286), powerIntervalFromScaled (2073111199823634767/1000000000000000000:ℚ) (28876327623180,28920055801567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164), powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750)⟩,⟨powerIntervalFromScaled (499421494609533271/250000000000000000:ℚ) (27360907873192,27400233452571), powerIntervalFromScaled (1041548188212813441/500000000000000000:ℚ) (29078851924031,29123177232081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134)⟩,⟨powerIntervalFromScaled (435031902516183271/250000000000000000:ℚ) (22383919865949,22409670992366), powerIntervalFromScaled (909637637032013441/500000000000000000:ℚ) (23879985630140,23909665113209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (502086096347858271/250000000000000000:ℚ) (27573500730567,27613436839960), powerIntervalFromScaled (1045880326526263441/500000000000000000:ℚ) (29254943076262,29299789218721)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720)⟩,⟨powerIntervalFromScaled (1008867643028065417/500000000000000000:ℚ) (27761237421983,27801714629659), powerIntervalFromScaled (2103876544089875177/1000000000000000000:ℚ) (29501740520179,29547319179737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252)⟩,⟨powerIntervalFromScaled (878397782828965417/500000000000000000:ℚ) (22696461191555,22723021472947), powerIntervalFromScaled (1836603660743075177/1000000000000000000:ℚ) (24211542915240,24242111456313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1013151828740215417/500000000000000000:ℚ) (27932877551862,27973851054178), powerIntervalFromScaled (2110406626364075177/1000000000000000000:ℚ) (29635024949175,29681000439320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927)⟩,⟨powerIntervalFromScaled (1018900097656425261/500000000000000000:ℚ) (28163692850611,28205336129518), powerIntervalFromScaled (2124674312315326619/1000000000000000000:ℚ) (29926892599676,29973740064686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254)⟩,⟨powerIntervalFromScaled (886728667759325261/500000000000000000:ℚ) (23010236566974,23037615392133), powerIntervalFromScaled (1853927357748026619/1000000000000000000:ℚ) (24544434892443,24575902606136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1022128866270925261/500000000000000000:ℚ) (28293600493278,28335621928358), powerIntervalFromScaled (2129048967673926619/1000000000000000000:ℚ) (30016561842798,30063678020822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667)⟩,⟨powerIntervalFromScaled (64308768452580287/31250000000000000:ℚ) (28568266274478,28611090056683), powerIntervalFromScaled (429097911288391943/200000000000000000:ℚ) (30354300223261,30402431938393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383)⟩,⟨powerIntervalFromScaled (13985256115764603/7812500000000000:ℚ) (23325234967319,23353441684165), powerIntervalFromScaled (374249243562711943/200000000000000000:ℚ) (24878650285328,24911027245009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (32221976102063581/15625000000000000:ℚ) (28655658508289,28698738372866), powerIntervalFromScaled (429537505266851943/200000000000000000:ℚ) (30399542447102,30447810609757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1038988178524687231/500000000000000000:ℚ) (28974949897932,29018968604600), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (903380886009937231/500000000000000000:ℚ) (23641445464311,23670489379905), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1040074866362087231/500000000000000000:ℚ) (29019040638560,29063189386260), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569)⟩,⟨powerIntervalFromScaled (85955091826065771/250000000000000000:ℚ) (2111596188053,2116280529392), powerIntervalFromScaled (315133740975747427/500000000000000000:ℚ) (5104859098822,5109752391073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670)⟩,⟨powerIntervalFromScaled (97508597273540771/250000000000000000:ℚ) (2537417295180,2542380694668), powerIntervalFromScaled (330990168798947427/500000000000000000:ℚ) (5483264491634,5487961298899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786)⟩,⟨powerIntervalFromScaled (243740678565529513/500000000000000000:ℚ) (3511341628492,3516581961487), powerIntervalFromScaled (156948881771785317/250000000000000000:ℚ) (5075721307857,5080628109699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932)⟩,⟨powerIntervalFromScaled (270563932358229513/500000000000000000:ℚ) (4088076644278,4093290606843), powerIntervalFromScaled (168458303522760317/250000000000000000:ℚ) (5626856572234,5631468941281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091)⟩,⟨powerIntervalFromScaled (540605652543894803/1000000000000000000:ℚ) (4082331287865,4087546114048), powerIntervalFromScaled (611462034502442527/1000000000000000000:ℚ) (4884513588218,4889503067203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497)⟩,⟨powerIntervalFromScaled (598032675203294803/1000000000000000000:ℚ) (4729038168588,4734087033011), powerIntervalFromScaled (664970760004042527/1000000000000000000:ℚ) (5519382228706,5524058295849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (273207689544347831/500000000000000000:ℚ) (4146392055011,4151596603668), powerIntervalFromScaled (616641904880596209/1000000000000000000:ℚ) (4944902214986,4949866714694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (303831569999847831/500000000000000000:ℚ) (4840372964165,4845380029580), powerIntervalFromScaled (673954181501696209/1000000000000000000:ℚ) (5628328024517,5632939501047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647)⟩,⟨powerIntervalFromScaled (136931402066841113/250000000000000000:ℚ) (4160882404961,4166084432543), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203)⟩,⟨powerIntervalFromScaled (153208150102941113/250000000000000000:ℚ) (4900469455711,4905452437509), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3487839316962,3504578221265)⟩,⟨powerIntervalFromScaled (562671005226518721/1000000000000000000:ℚ) (4327285124215,4332453108913), powerIntervalFromScaled (299445357417351351/500000000000000000:ℚ) (4738924701685,4743970004126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337)⟩,⟨powerIntervalFromScaled (629721551019318721/1000000000000000000:ℚ) (5098419523598,5103315821963), powerIntervalFromScaled (331968055789001351/500000000000000000:ℚ) (5506877538299,5511560824296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635)⟩,⟨powerIntervalFromScaled (657574122189518721/1000000000000000000:ℚ) (5430182755708,5434909428938), powerIntervalFromScaled (345887708905851351/500000000000000000:ℚ) (5846417694535,5850890906298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3487839316962,3504578221265), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517)⟩,⟨powerIntervalFromScaled (69987529835235109/125000000000000000:ℚ) (4296281068952,4301456098227), powerIntervalFromScaled (148988064851512687/250000000000000000:ℚ) (4705094023888,4710151392941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629)⟩,⟨powerIntervalFromScaled (78612922871335109/125000000000000000:ℚ) (5088773524434,5093674304056), powerIntervalFromScaled (165738978816037687/250000000000000000:ℚ) (5495039157316,5499729240252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2539676078725,2555547051635), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (82083043752535109/125000000000000000:ℚ) (5419242897089,5423975633929), powerIntervalFromScaled (172692145807437687/250000000000000000:ℚ) (5834027302933,5838508684517)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3855290100077,3872029183229)⟩,⟨powerIntervalFromScaled (111202912814258619/200000000000000000:ℚ) (4252919449492,4258103796025), powerIntervalFromScaled (591898261404020011/1000000000000000000:ℚ) (4658544946769,4663618351911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978)⟩,⟨powerIntervalFromScaled (125395835279278619/200000000000000000:ℚ) (5066110190062,5071021395867), powerIntervalFromScaled (660869770399820011/1000000000000000000:ℚ) (5469870220446,5474574633191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355)⟩,⟨powerIntervalFromScaled (130918138391738619/200000000000000000:ℚ) (5394333369969,5399079795916), powerIntervalFromScaled (688598370027220011/1000000000000000000:ℚ) (5807348088094,5811846933774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3855290100077,3872029183229), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324)⟩,⟨powerIntervalFromScaled (137753987910584051/250000000000000000:ℚ) (4197341407156,4202536774039), powerIntervalFromScaled (586730880825596449/1000000000000000000:ℚ) (4599422503947,4604515320655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162)⟩,⟨powerIntervalFromScaled (155987683414634051/250000000000000000:ℚ) (5030505449151,5035432742911), powerIntervalFromScaled (657679653305796449/1000000000000000000:ℚ) (5431452197362,5436178164948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2869937399113,2886267904355), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (162838599402809051/250000000000000000:ℚ) (5355529806919,5360297230853), powerIntervalFromScaled (685266150921996449/1000000000000000000:ℚ) (5766458618258,5770983890995)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961)⟩,⟨powerIntervalFromScaled (524779706822140109/1000000000000000000:ℚ) (3909423001739,3914658353222), powerIntervalFromScaled (74087408042240071/125000000000000000:ℚ) (4667730768865,4672801061767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923)⟩,⟨powerIntervalFromScaled (601680295925940109/1000000000000000000:ℚ) (4771111590797,4776145093542), powerIntervalFromScaled (83204316838340071/125000000000000000:ℚ) (5527409244795,5532080656741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4862508908779,4878471495578)⟩,⟨powerIntervalFromScaled (508223965986778621/1000000000000000000:ℚ) (3731072981368,3736318079172), powerIntervalFromScaled (575629903676362577/1000000000000000000:ℚ) (4473214886052,4478345500320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101)⟩,⟨powerIntervalFromScaled (589123319734478621/1000000000000000000:ℚ) (4626766098521,4631850071275), powerIntervalFromScaled (652565205001362577/1000000000000000000:ℚ) (5370037252139,5374796872289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685)⟩,⟨powerIntervalFromScaled (615101087176078621/1000000000000000000:ℚ) (4926914559538,4931886610123), powerIntervalFromScaled (679371431659362577/1000000000000000000:ℚ) (5694347125068,5698917995830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4862508908779,4878471495578), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769)⟩,⟨powerIntervalFromScaled (48724699819101873/100000000000000000:ℚ) (3508882985386,3514123156438), powerIntervalFromScaled (55417015383873903/100000000000000000:ℚ) (4232385341351,4237573880758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446)⟩,⟨powerIntervalFromScaled (57217695442331873/100000000000000000:ℚ) (4434183197390,4439324480779), powerIntervalFromScaled (63514048502673903/100000000000000000:ℚ) (5162451739439,5167317633635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (59707814513221873/100000000000000000:ℚ) (4718047458489,4723100248154), powerIntervalFromScaled (66112608668873903/100000000000000000:ℚ) (5472960675006,5477663337083)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (103483909706644511/250000000000000000:ℚ) (2767045490156,2772115837777), powerIntervalFromScaled (544147203311815623/1000000000000000000:ℚ) (4121344886877,4126553623041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (126754558513794511/250000000000000000:ℚ) (3718186316574,3723431654829), powerIntervalFromScaled (629186388641115623/1000000000000000000:ℚ) (5092109443542,5097008676334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251782182523362769/500000000000000000:ℚ) (3681349406906,3686595080774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (298419224866062769/500000000000000000:ℚ) (4715288802233,4720342571407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1121767322427/2000000000000:ℚ) (4307277273807,4312449840941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331)⟩,⟨powerIntervalFromScaled (425248574001178621/1000000000000000000:ℚ) (2877884753296,2882996855234), powerIntervalFromScaled (863988996668015623/1000000000000000000:ℚ) (8081956848968,8084409574056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (682510746124915623/1000000000000000000:ℚ) (5732715694326,5737262464458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618)⟩,⟨powerIntervalFromScaled (145258186312558619/200000000000000000:ℚ) (6276113863765,6280281145721), powerIntervalFromScaled (122420958429565071/125000000000000000:ℚ) (9700886136344,9701305916199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20399515379540,20466031560594)⟩,⟨powerIntervalFromScaled (109237334023318619/200000000000000000:ℚ) (4143864295737,4149069276798), powerIntervalFromScaled (98572364716765071/125000000000000000:ℚ) (7075261511218,7078750407398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248)⟩,⟨powerIntervalFromScaled (122533086438438619/200000000000000000:ℚ) (4898522441765,4903506220350), powerIntervalFromScaled (108863507612440071/125000000000000000:ℚ) (8176405210408,8178751195380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (213598004734016113/250000000000000000:ℚ) (7951524786128,7954122331329), powerIntervalFromScaled (282127350316312687/250000000000000000:ℚ) (11922605468949,11925597573188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20399515379540,20466031560594), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (166281665371516113/250000000000000000:ℚ) (5521267214054,5525942189509), powerIntervalFromScaled (232083442975437687/250000000000000000:ℚ) (8973403287274,8974788403818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (186701962916566113/250000000000000000:ℚ) (6536020182687,6539981893031), powerIntervalFromScaled (256813257133862687/250000000000000000:ℚ) (10398850945640,10399431300535)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810)⟩,⟨powerIntervalFromScaled (509686561253547831/500000000000000000:ℚ) (10283027255177,10283436788472), powerIntervalFromScaled (1170487988400296209/1000000000000000000:ℚ) (12573113985649,12577222728628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (25206675847/17131648000:ℚ) (23296945863226,23387088270347)⟩,⟨powerIntervalFromScaled (410437643177397831/500000000000000000:ℚ) (7501262111350,7504335862073), powerIntervalFromScaled (965591035853996209/1000000000000000000:ℚ) (9502754127563,9503444766852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (154366521869/102789888000:ℚ) (24364638384589,24463917151573)⟩,⟨powerIntervalFromScaled (459487547955147831/500000000000000000:ℚ) (8841937895159,8843488696668), powerIntervalFromScaled (1073273923976596209/1000000000000000000:ℚ) (11083321508980,11084948325921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990)⟩,⟨powerIntervalFromScaled (1085286089175794803/1000000000000000000:ℚ) (11264209196633,11266122816527), powerIntervalFromScaled (1242317008889642527/1000000000000000000:ℚ) (13710880782539,13717056855817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25206675847/17131648000:ℚ) (23296945863226,23387088270347), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170)⟩,⟨powerIntervalFromScaled (882145963575594803/1000000000000000000:ℚ) (8330538530238,8332706995790), powerIntervalFromScaled (1032680528007642527/1000000000000000000:ℚ) (10478863050910,10479562488908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/102789888000:ℚ) (24364638384589,24463917151573), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (988915215711894803/1000000000000000000:ℚ) (9838946154592,9839173786053), powerIntervalFromScaled (1149441680124042527/1000000000000000000:ℚ) (12245626393994,12249166809991)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932)⟩,⟨powerIntervalFromScaled (1150979097754113803/1000000000000000000:ℚ) (12269457554160,12273038908752), powerIntervalFromScaled (328496684263310317/250000000000000000:ℚ) (14876335808336,14884769536659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541)⟩,⟨powerIntervalFromScaled (943179678933913803/1000000000000000000:ℚ) (9183193186917,9184308245884), powerIntervalFromScaled (274898199553535317/250000000000000000:ℚ) (11480839707520,11483102259397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756)⟩,⟨powerIntervalFromScaled (1058927227780613803/1000000000000000000:ℚ) (10868482113209,10869773783104), powerIntervalFromScaled (306437123033910317/250000000000000000:ℚ) (13445712088394,13451393855508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229)⟩,⟨powerIntervalFromScaled (608216974437479513/500000000000000000:ℚ) (13297351154292,13302759611134), powerIntervalFromScaled (55419061816155339/40000000000000000:ℚ) (16068022855238,16078900103043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263)⟩,⟨powerIntervalFromScaled (501979246802079513/500000000000000000:ℚ) (10057629852128,10057712323351), powerIntervalFromScaled (46652299412291339/40000000000000000:ℚ) (12507849211745,12511843710138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (564497364022729513/500000000000000000:ℚ) (11930064286572,11933068911975), powerIntervalFromScaled (52087024498787339/40000000000000000:ℚ) (14682232046251,14690280419706)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229), powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382)⟩,⟨powerIntervalFromScaled (1304678567059837611/1000000000000000000:ℚ) (14723298992266,14731428591686), powerIntervalFromScaled (699712027116197427/500000000000000000:ℚ) (16303841371657,16315217446091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26943122477118,27065337120988)⟩,⟨powerIntervalFromScaled (1087510583892237611/1000000000000000000:ℚ) (11297807499093,11299774849307), powerIntervalFromScaled (588930445296497427/500000000000000000:ℚ) (12688475842998,12692787707383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (22052360267/13705318400:ℚ) (28338667736354,28473777610845)⟩,⟨powerIntervalFromScaled (1222147397640437611/1000000000000000000:ℚ) (13388293299856,13393869011152), powerIntervalFromScaled (659352469789347427/500000000000000000:ℚ) (14954097000763,14962686127241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231)⟩,⟨powerIntervalFromScaled (668919859642211281/500000000000000000:ℚ) (15270754250583,15279982125061), powerIntervalFromScaled (717190773543821373/500000000000000000:ℚ) (16899580025639,16912237834121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26943122477118,27065337120988), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501)⟩,⟨powerIntervalFromScaled (559159682137711281/500000000000000000:ℚ) (11766335542796,11769066855806), powerIntervalFromScaled (605209980007321373/500000000000000000:ℚ) (13201834781068,13207068528315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/13705318400:ℚ) (28338667736354,28473777610845), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (628936945099511281/500000000000000000:ℚ) (13961326852004,13967976521838), powerIntervalFromScaled (678159997544771373/500000000000000000:ℚ) (15578541097885,15588398827607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192)⟩,⟨powerIntervalFromScaled (1370933940916108739/1000000000000000000:ℚ) (15823289316576,15833654114096), powerIntervalFromScaled (146928129345798327/100000000000000000:ℚ) (17500954851799,17514936983206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501), powerIntervalFromScaled (54862992749/34263296000:ℚ) (28037951512759,28170255366262)⟩,⟨powerIntervalFromScaled (1149057181882108739/1000000000000000000:ℚ) (12239668638173,12243198829933), powerIntervalFromScaled (124291699396498327/100000000000000000:ℚ) (13720513489104,13726707657767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29534208561689,29680618154116)⟩,⟨powerIntervalFromScaled (1293607944780008739/1000000000000000000:ℚ) (14541930727754,14549702842204), powerIntervalFromScaled (139395327275038327/100000000000000000:ℚ) (16211215786590,16222395344653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845)⟩,⟨powerIntervalFromScaled (1403959262141882697/1000000000000000000:ℚ) (16380751701533,16392291522526), powerIntervalFromScaled (1504121142964332937/1000000000000000000:ℚ) (18107809388137,18123157870577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (28037951512759,28170255366262), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957)⟩,⟨powerIntervalFromScaled (1179722096104282697/1000000000000000000:ℚ) (12717649641343,12722013111052), powerIntervalFromScaled (1275349872475532937/1000000000000000000:ℚ) (14244351462590,14251544060410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29534208561689,29680618154116), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1329347800997282697/1000000000000000000:ℚ) (15129967491796,15138910206127), powerIntervalFromScaled (1431602844197232937/1000000000000000000:ℚ) (16851981958860,16864536241784)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100)⟩,⟨powerIntervalFromScaled (287382752295601309/200000000000000000:ℚ) (16942992361027,16955744758302), powerIntervalFromScaled (1538898998489169573/1000000000000000000:ℚ) (18719990531842,18736746831911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796)⟩,⟨powerIntervalFromScaled (242062442838921309/200000000000000000:ℚ) (13200125485531,13205356115271), powerIntervalFromScaled (1307716528358769573/1000000000000000000:ℚ) (14773192129416,14781420632359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504)⟩,⟨powerIntervalFromScaled (273018348934361309/200000000000000000:ℚ) (15725303655476,15735464792432), powerIntervalFromScaled (1469266832129569573/1000000000000000000:ℚ) (17500704303585,17514685877020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100), powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336)⟩,⟨powerIntervalFromScaled (7348977818104019/5000000000000000:ℚ) (17509865513682,17523867492520), powerIntervalFromScaled (1573612813774104853/1000000000000000000:ℚ) (19337348367311,19355553389540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765)⟩,⟨powerIntervalFromScaled (6204128445645019/5000000000000000:ℚ) (13686946938072,13693078092660), powerIntervalFromScaled (1340014944817004853/1000000000000000000:ℚ) (15306882623193,15316183974729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (7004190528636019/5000000000000000:ℚ) (16327809428973,16339236477261), powerIntervalFromScaled (1506943407952804853/1000000000000000000:ℚ) (18157251075453,18172712172095)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336), powerIntervalFromScaled (117110226731/68526592000:ℚ) (32336361900331,32510115586633)⟩,⟨powerIntervalFromScaled (189485019194657353/125000000000000000:ℚ) (18314086503566,18329906098647), powerIntervalFromScaled (1577989516687565429/1000000000000000000:ℚ) (19415627805936,19434018555427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765), powerIntervalFromScaled (339560452289/205579776000:ℚ) (30011064868158,30162044246794)⟩,⟨powerIntervalFromScaled (160567254216019853/125000000000000000:ℚ) (14393864421087,14401347086339), powerIntervalFromScaled (1343182382703665429/1000000000000000000:ℚ) (15359538355868,15368947015699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (40954383353/24185856000:ℚ) (31691168542716,31858523361018)⟩,⟨powerIntervalFromScaled (181232821542832353/125000000000000000:ℚ) (17165530117790,17178769879510), powerIntervalFromScaled (1512830294126065429/1000000000000000000:ℚ) (18260515619749,18276212544296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (32336361900331,32510115586633), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517)⟩,⟨powerIntervalFromScaled (191553054580608523/125000000000000000:ℚ) (18605540109312,18622031005859), powerIntervalFromScaled (1595134933793590953/1000000000000000000:ℚ) (19723231606167,19742356537381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339560452289/205579776000:ℚ) (30011064868158,30162044246794), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855)⟩,⟨powerIntervalFromScaled (162486841678446023/125000000000000000:ℚ) (14644840011299,14652814570198), powerIntervalFromScaled (1359117495827390953/1000000000000000000:ℚ) (15625300137817,15635254320381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/24185856000:ℚ) (31691168542716,31858523361018), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (183488137610421023/125000000000000000:ℚ) (17477116796248,17491045863152), powerIntervalFromScaled (1531505132194790953/1000000000000000000:ℚ) (18589307413507,18605760748820)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377)⟩,⟨powerIntervalFromScaled (193618720061011287/125000000000000000:ℚ) (18898091056450,18915262348921), powerIntervalFromScaled (1612262984772426843/1000000000000000000:ℚ) (20032028121278,20051896983074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855), powerIntervalFromScaled (114175626553/68526592000:ℚ) (30588223212373,30744780261894)⟩,⟨powerIntervalFromScaled (164403938073923787/125000000000000000:ℚ) (14896838648247,14905313293203), powerIntervalFromScaled (1375034207424126843/1000000000000000000:ℚ) (15892172715814,15902681205315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (702525191363/411159552000:ℚ) (32322639899475,32496256872259)⟩,⟨powerIntervalFromScaled (185743446864623787/125000000000000000:ℚ) (17790448258636,17805078501986), powerIntervalFromScaled (1550181868460626843/1000000000000000000:ℚ) (18919960370712,18937182786866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273)⟩,⟨powerIntervalFromScaled (391363976226740771/250000000000000000:ℚ) (19191722164234,19209582878312), powerIntervalFromScaled (407343358276488597/250000000000000000:ℚ) (20341999762413,20362622233753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (30588223212373,30744780261894), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256)⟩,⟨powerIntervalFromScaled (332637032599615771/250000000000000000:ℚ) (15149842907222,15158825765569), powerIntervalFromScaled (347733071126063597/250000000000000000:ℚ) (16160138283809,16171209798227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702525191363/411159552000:ℚ) (32322639899475,32496256872259), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (375997449777165771/250000000000000000:ℚ) (18105509474451,18120852723033), powerIntervalFromScaled (392215073225063597/250000000000000000:ℚ) (19252459252503,19270463377553)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970)⟩,⟨powerIntervalFromScaled (1581942652203081173/1000000000000000000:ℚ) (19486416420111,19504975512735), powerIntervalFromScaled (205808255617546549/125000000000000000:ℚ) (20653129106845,20674514796798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256), powerIntervalFromScaled (345493307029/205579776000:ℚ) (31171360480570,31333603973717)⟩,⟨powerIntervalFromScaled (1345844396482881173/1000000000000000000:ℚ) (15403835555832,15413334689858), powerIntervalFromScaled (175851437089384049/125000000000000000:ℚ) (16429179225006,16440822416099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32960886855577,33140890986860)⟩,⟨powerIntervalFromScaled (1522031580484881173/1000000000000000000:ℚ) (18422285596174,18438353636237), powerIntervalFromScaled (198442524753671549/125000000000000000:ℚ) (19586788999741,19605587419632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966)⟩,⟨powerIntervalFromScaled (1598409787109043383/1000000000000000000:ℚ) (19782156975817,19801423335228), powerIntervalFromScaled (66541623561209781/40000000000000000:ℚ) (20965398894152,20987557341898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (31171360480570,31333603973717), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525)⟩,⟨powerIntervalFromScaled (1361120090884443383/1000000000000000000:ℚ) (15658799549019,15668822955999), powerIntervalFromScaled (56906864651445781/40000000000000000:ℚ) (16699278107021,16711501560322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32960886855577,33140890986860), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1540072728385143383/1000000000000000000:ℚ) (18740761954201,18757566529404), powerIntervalFromScaled (64248855153909781/40000000000000000:ℚ) (19922934728054,19942539986537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966), powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529)⟩,⟨powerIntervalFromScaled (1614857096738025761/1000000000000000000:ℚ) (20078927143596,20098909589375), powerIntervalFromScaled (1680596836685814823/1000000000000000000:ℚ) (21278792022551,21301732697392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31760486476722,31928525890432)⟩,⟨powerIntervalFromScaled (1376375003998125761/1000000000000000000:ℚ) (15914718024235,15925273636468), powerIntervalFromScaled (1438512417976114823/1000000000000000000:ℚ) (16970417677213,16983229912043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33605920915299,33792438038550)⟩,⟨powerIntervalFromScaled (1558113054411925761/1000000000000000000:ℚ) (19060924051927,19078476863289), powerIntervalFromScaled (1624903632787914823/1000000000000000000:ℚ) (20260881723120,20281306321669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724)⟩,⟨powerIntervalFromScaled (203910546317012153/125000000000000000:ℚ) (20376710392583,20397417675695), powerIntervalFromScaled (848817280860225439/500000000000000000:ℚ) (21593291545350,21617023846725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31760486476722,31928525890432), powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727)⟩,⟨powerIntervalFromScaled (173951116065849653/125000000000000000:ℚ) (16171574296837,16182669981688), powerIntervalFromScaled (727166839510375439/500000000000000000:ℚ) (17242580858214,17255990327685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33605920915299,33792438038550), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (197019046548062153/125000000000000000:ℚ) (19382757561075,19401070266923), powerIntervalFromScaled (821793379831875439/500000000000000000:ℚ) (20600615436098,20621871833832)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446)⟩,⟨powerIntervalFromScaled (164769140023508843/100000000000000000:ℚ) (20675490345286,20696931148134), powerIntervalFromScaled (1714653540400604101/1000000000000000000:ℚ) (21908880667530,21933413925031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32355610936851,32529556448274)⟩,⟨powerIntervalFromScaled (140682165943458843/100000000000000000:ℚ) (16429351855657,16440995415601), powerIntervalFromScaled (1470135179083404101/1000000000000000000:ℚ) (17515750743629,17529765834667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658)⟩,⟨powerIntervalFromScaled (159419049829308843/100000000000000000:ℚ) (19706248317183,19725332533110), powerIntervalFromScaled (1662270561621804101/1000000000000000000:ℚ) (20942121479269,20964222092882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446), powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451)⟩,⟨powerIntervalFromScaled (208009747475994023/125000000000000000:ℚ) (20975250774231,20997433710701), powerIntervalFromScaled (69266142055867907/40000000000000000:ℚ) (22225542742449,22250886215841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32355610936851,32529556448274), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543)⟩,⟨powerIntervalFromScaled (177751624237744023/125000000000000000:ℚ) (16688034358748,16700233531416), powerIntervalFromScaled (59436668008235907/40000000000000000:ℚ) (17789910593901,17804539627259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (201528406281856523/125000000000000000:ℚ) (20031382315285,20051249614109), powerIntervalFromScaled (67238193723715907/40000000000000000:ℚ) (21285385621826,21308342825509)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388)⟩,⟨powerIntervalFromScaled (1680443905423236613/1000000000000000000:ℚ) (21275975598674,21298909214192), powerIntervalFromScaled (1748634375736031581/1000000000000000000:ℚ) (22543261268661,22569424147907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644)⟩,⟨powerIntervalFromScaled (1437182731281236613/1000000000000000000:ℚ) (16947605629277,16960368087511), powerIntervalFromScaled (1501678026761631581/1000000000000000000:ℚ) (18065043832333,18080295062619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494)⟩,⟨powerIntervalFromScaled (1630262448470136613/1000000000000000000:ℚ) (20358145705740,20378807617464), powerIntervalFromScaled (1699639410746631581/1000000000000000000:ℚ) (21630393785846,21654219911227)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823)⟩,⟨powerIntervalFromScaled (1696788975403941411/1000000000000000000:ℚ) (21577648881485,21601341653073), powerIntervalFromScaled (353119159351180509/200000000000000000:ℚ) (22862019886833,22889011292120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359)⟩,⟨powerIntervalFromScaled (1452330673055141411/1000000000000000000:ℚ) (17208049651612,17221383003515), powerIntervalFromScaled (303483789081900509/200000000000000000:ℚ) (18341134041267,18357015656964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1648295915181541411/1000000000000000000:ℚ) (20686524790246,20707992802021), powerIntervalFromScaled (343664814689120509/200000000000000000:ℚ) (21977132042390,22001839378467)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35874099094216,36083964762235)⟩,⟨powerIntervalFromScaled (1720712706931773261/1000000000000000000:ℚ) (22021582875746,22046403749028), powerIntervalFromScaled (883268616677920529/500000000000000000:ℚ) (22879753380703,22906791066900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359), powerIntervalFromScaled (713234819333/411159552000:ℚ) (33411541591717,33596089980016)⟩,⟨powerIntervalFromScaled (1475056339541773261/1000000000000000000:ℚ) (17601099340313,17615304904086), powerIntervalFromScaled (758874877566970529/500000000000000000:ℚ) (18346950354198,18362845314288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (97660452611/54821273600:ℚ) (35414853540935,35619936935843)⟩,⟨powerIntervalFromScaled (1673927191380173261/1000000000000000000:ℚ) (21156070343525,21178703913944), powerIntervalFromScaled (860067225358320529/500000000000000000:ℚ) (22010819348861,22035612717941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35874099094216,36083964762235), powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276)⟩,⟨powerIntervalFromScaled (432227486050417983/250000000000000000:ℚ) (22174341070764,22199553098992), powerIntervalFromScaled (887481045189958943/500000000000000000:ℚ) (23038640410965,23066093636451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713234819333/411159552000:ℚ) (33411541591717,33596089980016), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177)⟩,⟨powerIntervalFromScaled (370663548487942983/250000000000000000:ℚ) (17733124617634,17747625987545), powerIntervalFromScaled (762781867685008943/500000000000000000:ℚ) (18484503558851,18500714874708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/54821273600:ℚ) (35414853540935,35619936935843), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701)⟩,⟨powerIntervalFromScaled (420746347218392983/250000000000000000:ℚ) (21322795366758,21345846404519), powerIntervalFromScaled (864716566261208943/500000000000000000:ℚ) (22184102053737,22209339127368)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276), powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259)⟩,⟨powerIntervalFromScaled (69484075310808437/40000000000000000:ℚ) (22327329772407,22352935054722), powerIntervalFromScaled (356676389614932233/200000000000000000:ℚ) (23197776021884,23225647008160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177), powerIntervalFromScaled (238733748901/137053184000:ℚ) (33716622832479,33904263499236)⟩,⟨powerIntervalFromScaled (59609860664692437/40000000000000000:ℚ) (17865361323881,17880160382779), powerIntervalFromScaled (306674493354472233/200000000000000000:ℚ) (18622284667807,18638814331225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701), powerIntervalFromScaled (1471207463527/822319104000:ℚ) (35749292536172,35957855854189)⟩,⟨powerIntervalFromScaled (67681723341172437/40000000000000000:ℚ) (21489919488361,21513390864370), powerIntervalFromScaled (347746340453532233/200000000000000000:ℚ) (22357806679008,22383490481004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246)⟩,⟨powerIntervalFromScaled (1745288498118574201/1000000000000000000:ℚ) (22480547035865,22506547662851), powerIntervalFromScaled (1791796780283087231/1000000000000000000:ℚ) (23357158224080,23385449183969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238733748901/137053184000:ℚ) (33716622832479,33904263499236), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324)⟩,⟨powerIntervalFromScaled (1497833283405174201/1000000000000000000:ℚ) (17997807510845,18012906133482), powerIntervalFromScaled (1541175923590887231/1000000000000000000:ℚ) (18760291689904,18777141684455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1471207463527/822319104000:ℚ) (35749292536172,35957855854189), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1701100253774474201/1000000000000000000:ℚ) (21657441047155,21681335626933), powerIntervalFromScaled (1748030136946387231/1000000000000000000:ℚ) (22531931539671,22558065088511)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052)⟩,⟨powerIntervalFromScaled (175346976585361357/100000000000000000:ℚ) (22633990924615,22660388978302), powerIntervalFromScaled (450051640245572793/250000000000000000:ℚ) (23516785036410,23545498174055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324), powerIntervalFromScaled (719167674073/411159552000:ℚ) (34023211486540,34213972538308)⟩,⟨powerIntervalFromScaled (150541447030621357/100000000000000000:ℚ) (18130461239527,18145861292555), powerIntervalFromScaled (387243520051972793/250000000000000000:ℚ) (18898522643116,18915694944154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (1477508137889/822319104000:ℚ) (36085440305521,36297515873025)⟩,⟨powerIntervalFromScaled (171015687815431357/100000000000000000:ℚ) (21825358390529,21849679034209), powerIntervalFromScaled (439332103419897793/250000000000000000:ℚ) (22706474959224,22733061268050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242)⟩,⟨powerIntervalFromScaled (352329132341399523/200000000000000000:ℚ) (22787659510339,22814457064207), powerIntervalFromScaled (361722252856245951/200000000000000000:ℚ) (23676654485861,23705791996731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (719167674073/411159552000:ℚ) (34023211486540,34213972538308), powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794)⟩,⟨powerIntervalFromScaled (302598010686979523/200000000000000000:ℚ) (18263320580040,18279023922020), powerIntervalFromScaled (311353382227285951/200000000000000000:ℚ) (19036975554453,19054472129112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1477508137889/822319104000:ℚ) (36085440305521,36297515873025), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (343842587066599523/200000000000000000:ℚ) (21993669874368,22018419436695), powerIntervalFromScaled (353325301942685951/200000000000000000:ℚ) (22881435269555,22908477346170)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136)⟩,⟨powerIntervalFromScaled (1769816161533694619/1000000000000000000:ℚ) (22941550872834,22968749991818), powerIntervalFromScaled (227126358052511717/125000000000000000:ℚ) (23836764607484,23866328678375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794), powerIntervalFromScaled (722134101443/411159552000:ℚ) (34331308738189,34525218367125)⟩,⟨powerIntervalFromScaled (1520560009027394619/1000000000000000000:ℚ) (18396383611501,18412392092904), powerIntervalFromScaled (195569298877374217/125000000000000000:ℚ) (19175648459851,19193471267051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (494602937417/274106368000:ℚ) (36423298237019,36638918481115)⟩,⟨powerIntervalFromScaled (1728268404090894619/1000000000000000000:ℚ) (22162373862920,22187555193249), powerIntervalFromScaled (221990550302249217/125000000000000000:ℚ) (23056810810842,23084311657704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808)⟩,⟨powerIntervalFromScaled (1777981241311495951/1000000000000000000:ℚ) (23095663099946,23123265840441), powerIntervalFromScaled (182540533576908017/100000000000000000:ℚ) (23997113444313,24027106253352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (722134101443/411159552000:ℚ) (34331308738189,34525218367125), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385)⟩,⟨powerIntervalFromScaled (1528124313441395951/1000000000000000000:ℚ) (18529648421942,18545963885155), powerIntervalFromScaled (157233649462678017/100000000000000000:ℚ) (19314539404090,19332690394538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (494602937417/274106368000:ℚ) (36423298237019,36638918481115), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1737323263324395951/1000000000000000000:ℚ) (22331468728718,22357084671010), powerIntervalFromScaled (178522206928628017/100000000000000000:ℚ) (23232599931449,23260562545670)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808), powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088)⟩,⟨powerIntervalFromScaled (893070438569455881/500000000000000000:ℚ) (23249994287474,23278002697336), powerIntervalFromScaled (458448663206725219/250000000000000000:ℚ) (24157699047283,24188122763926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385), powerIntervalFromScaled (241700176271/137053184000:ℚ) (34640915767767,34838002251396)⟩,⟨powerIntervalFromScaled (767841471576905881/500000000000000000:ℚ) (18663113108197,18679737387527), powerIntervalFromScaled (395028299214425219/250000000000000000:ℚ) (19453646440679,19472127556872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36762867713913,36982065162149)⟩,⟨powerIntervalFromScaled (873188746022155881/500000000000000000:ℚ) (22500952852464,22527006245290), powerIntervalFromScaled (448629871983250219/250000000000000000:ℚ) (23408800987836,23437228361179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559)⟩,⟨powerIntervalFromScaled (1794295045234919909/1000000000000000000:ℚ) (23404542539101,23432958657655), powerIntervalFromScaled (368435758043916057/200000000000000000:ℚ) (24318519475146,24349376260188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241700176271/137053184000:ℚ) (34640915767767,34838002251396), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724)⟩,⟨powerIntervalFromScaled (1543235874760919909/1000000000000000000:ℚ) (18796775775826,18813710697504), powerIntervalFromScaled (317576894547216057/200000000000000000:ℚ) (19592967631778,19611780808007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36762867713913,36982065162149), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1755431069375519909/1000000000000000000:ℚ) (22670824622953,22697318299487), powerIntervalFromScaled (360763327218676057/200000000000000000:ℚ) (23585412344461,23614307463336)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563)⟩,⟨powerIntervalFromScaled (112652732621082709/62500000000000000:ℚ) (23559305966315,23588131824356), powerIntervalFromScaled (370111544539872781/200000000000000000:ℚ) (24479572794406,24510864799978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34952033751693,35152325452676)⟩,⟨powerIntervalFromScaled (96923942811001459/62500000000000000:ℚ) (18930634538997,18947881921182), powerIntervalFromScaled (319130059482132781/200000000000000000:ℚ) (19732501048092,19751648210446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (59856406439/32892764160:ℚ) (37104150114703,37326957394788)⟩,⟨powerIntervalFromScaled (110280248409663959/62500000000000000:ℚ) (22841082436949,22868019224970), powerIntervalFromScaled (362622698324372781/200000000000000000:ℚ) (23762432373679,23791798219140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199)⟩,⟨powerIntervalFromScaled (28290420057841009/15625000000000000:ℚ) (23714282688327,23743520308130), powerIntervalFromScaled (1858931425143841707/1000000000000000000:ℚ) (24640857079239,24672586448815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34952033751693,35152325452676), powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302)⟩,⟨powerIntervalFromScaled (48697642207166393/31250000000000000:ℚ) (19064687520415,19082249173200), powerIntervalFromScaled (1603410646154141707/1000000000000000000:ℚ) (19872244768792,19891727835156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (37104150114703,37326957394788), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (55423005841572643/31250000000000000:ℚ) (23011724699118,23039107421008), powerIntervalFromScaled (1822410032491341707/1000000000000000000:ℚ) (23939859455659,23969699003406)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325)⟩,⟨powerIntervalFromScaled (1818724507101021367/1000000000000000000:ℚ) (23869470832007,23899122227325), powerIntervalFromScaled (1867299872554343821/1000000000000000000:ℚ) (24802370411421,24834539279817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302), powerIntervalFromScaled (731033383553/411159552000:ℚ) (35264663862496,35468189228398)⟩,⟨powerIntervalFromScaled (1565860248666521367/1000000000000000000:ℚ) (19198932851218,19216810576633), powerIntervalFromScaled (1611165494361643821/1000000000000000000:ℚ) (20012196881416,20032017761479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (500903611779/274106368000:ℚ) (37447146813175,37673596652699)⟩,⟨powerIntervalFromScaled (1782587685961221367/1000000000000000000:ℚ) (23182749821916,23210581294660), powerIntervalFromScaled (1831706236791743821/1000000000000000000:ℚ) (24117691978290,24148008198658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558)⟩,⟨powerIntervalFromScaled (1826856568823191811/1000000000000000000:ℚ) (24024868531801,24054935707874), powerIntervalFromScaled (1875663040055376691/1000000000000000000:ℚ) (24964110880256,24996721373637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (35264663862496,35468189228398), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503)⟩,⟨powerIntervalFromScaled (1573390156147491811/1000000000000000000:ℚ) (19333368670892,19351564262910), powerIntervalFromScaled (1618914817549876691/1000000000000000000:ℚ) (20152355481787,20172516077043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (37447146813175,37673596652699), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1791638451215391811/1000000000000000000:ℚ) (23354156225512,23382439260695), powerIntervalFromScaled (1841002082729176691/1000000000000000000:ℚ) (24295928337092,24326724195055)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558), powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275)⟩,⟨powerIntervalFromScaled (917491522835746091/500000000000000000:ℚ) (24180473929666,24210958883223), powerIntervalFromScaled (117751306430786279/62500000000000000:ℚ) (25126076582495,25159130818375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35578807268838,35785594831904)⟩,⟨powerIntervalFromScaled (790457125122746091/500000000000000000:ℚ) (19467993127179,19486508371720), powerIntervalFromScaled (101666161959717529/62500000000000000:ℚ) (20292718673919,20313220877672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37791859178438,38021984404592)⟩,⟨powerIntervalFromScaled (900344231184596091/500000000000000000:ℚ) (23525942337689,23554679741496), powerIntervalFromScaled (115643596789017529/62500000000000000:ℚ) (24474566935118,24505845390285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614)⟩,⟨powerIntervalFromScaled (1843103914562290937/1000000000000000000:ℚ) (24336285174984,24367189894251), powerIntervalFromScaled (189237343643282899/100000000000000000:ℚ) (25288265622283,25321765709532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35578807268838,35785594831904), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633)⟩,⟨powerIntervalFromScaled (1588432508246190937/1000000000000000000:ℚ) (19602804375997,19621641050932), powerIntervalFromScaled (163439679153472899/100000000000000000:ℚ) (20433284569942,20454130267306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37791859178438,38021984404592), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1809737699206190937/1000000000000000000:ℚ) (23698106593762,23727301166977), powerIntervalFromScaled (185959261291232899/100000000000000000:ℚ) (24653606182895,24685370189506)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476)⟩,⟨powerIntervalFromScaled (1851219152525179333/1000000000000000000:ℚ) (24492300424516,24523626889219), powerIntervalFromScaled (1900720616162061673/1000000000000000000:ℚ) (25450676111074,25484624149916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35894465135550,36104543512473)⟩,⟨powerIntervalFromScaled (1595944907546579333/1000000000000000000:ℚ) (19737800581350,19756960456508), powerIntervalFromScaled (1642129393961761673/1000000000000000000:ℚ) (20574051290010,20595242357916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (38138288574958,38372122114261)⟩,⟨powerIntervalFromScaled (1818786141616279333/1000000000000000000:ℚ) (23870647436492,23900301974496), powerIntervalFromScaled (1868887254140561673/1000000000000000000:ℚ) (24833044498302,24865297005228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522)⟩,⟨powerIntervalFromScaled (232416092087616371/125000000000000000:ℚ) (24648517842309,24680268023677), powerIntervalFromScaled (477265604421161291/250000000000000000:ℚ) (25613306167565,25647704249587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35894465135550,36104543512473), powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952)⟩,⟨powerIntervalFromScaled (200431428206741371/125000000000000000:ℚ) (19872979915247,19892464752418), powerIntervalFromScaled (412464093656911291/250000000000000000:ℚ) (20715016962217,20736555269416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (38138288574958,38372122114261), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (228479221199341371/125000000000000000:ℚ) (24043563315999,24073680608772), powerIntervalFromScaled (469545362742136291/250000000000000000:ℚ) (25012880306517,25045624257256)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180)⟩,⟨powerIntervalFromScaled (1867432644341074091/1000000000000000000:ℚ) (24804935599640,24837111460414), powerIntervalFromScaled (958699408361416451/500000000000000000:ℚ) (25776153917644,25811004125796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952), powerIntervalFromScaled (739932665663/411159552000:ℚ) (36211638623653,36425036515352)⟩,⟨powerIntervalFromScaled (1610952040184774091/1000000000000000000:ℚ) (20008340557618,20028152110560), powerIntervalFromScaled (828788854820016451/500000000000000000:ℚ) (20856179722534,20878067129596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617)⟩,⟨powerIntervalFromScaled (1836880563241074091/1000000000000000000:ℚ) (24216852689680,24247435521798), powerIntervalFromScaled (943737591083266451/500000000000000000:ℚ) (25193112039925,25226350372599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640)⟩,⟨powerIntervalFromScaled (1875530852807102219/1000000000000000000:ℚ) (24961551874956,24994155369390), powerIntervalFromScaled (962864894557455943/500000000000000000:ℚ) (25939217494309,25974521902906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (36211638623653,36425036515352), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701)⟩,⟨powerIntervalFromScaled (1618446728864102219/1000000000000000000:ℚ) (20143880696237,20164020710678), powerIntervalFromScaled (832646687610505943/500000000000000000:ℚ) (20997537714703,21019776074028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1845926502758302219/1000000000000000000:ℚ) (24390514022130,24421565172764), powerIntervalFromScaled (948384213307305943/500000000000000000:ℚ) (25373738138037,25407473785393)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640), powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858)⟩,⟨powerIntervalFromScaled (1883623339568595371/1000000000000000000:ℚ) (25118364853783,25151397927652), powerIntervalFromScaled (1934055310814249447/1000000000000000000:ℚ) (26102495037597,26138255712328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783)⟩,⟨powerIntervalFromScaled (1625935469524195371/1000000000000000000:ℚ) (20279598526637,20300068740283), powerIntervalFromScaled (1673003347706749447/1000000000000000000:ℚ) (21139089090177,21161680245992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727)⟩,⟨powerIntervalFromScaled (1854971568451795371/1000000000000000000:ℚ) (24564545785057,24596068027973), powerIntervalFromScaled (1906061163301149447/1000000000000000000:ℚ) (25554757047401,25588992936806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556)⟩,⟨powerIntervalFromScaled (1891710082203481761/1000000000000000000:ℚ) (25275372728695,25308837319298), powerIntervalFromScaled (1942375357888954941/1000000000000000000:ℚ) (26265984694542,26302203692468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132)⟩,⟨powerIntervalFromScaled (1633418240103881761/1000000000000000000:ℚ) (20415492252039,20436294394578), powerIntervalFromScaled (1680707603546554941/1000000000000000000:ℚ) (21280832008041,21303777796408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1864015740728481761/1000000000000000000:ℚ) (24738946457206,24770942560767), powerIntervalFromScaled (1915353371322754941/1000000000000000000:ℚ) (25736167221547,25770906274986)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223)⟩,⟨powerIntervalFromScaled (75991642335832829/40000000000000000:ℚ) (25432573699215,25466471735381), powerIntervalFromScaled (975344953260144107/500000000000000000:ℚ) (26429684619096,26466363988657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036)⟩,⟨powerIntervalFromScaled (65635800745884829/40000000000000000:ℚ) (20551560083264,20572695876371), powerIntervalFromScaled (844203059650794107/500000000000000000:ℚ) (21422764634931,21446066883749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847)⟩,⟨powerIntervalFromScaled (74922360003828829/40000000000000000:ℚ) (24913714524279,24946187251438), powerIntervalFromScaled (962322514941344107/500000000000000000:ℚ) (25917967120891,25953212254967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115)⟩,⟨powerIntervalFromScaled (190786624593601549/100000000000000000:ℚ) (25589965971780,25624299373875), powerIntervalFromScaled (1958998933001644681/1000000000000000000:ℚ) (26593592972065,26630734753084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036), powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537)⟩,⟨powerIntervalFromScaled (164836578330281549/100000000000000000:ℚ) (20687800238672,20709271396014), powerIntervalFromScaled (1696098871643844681/1000000000000000000:ℚ) (21564885144961,21588545673971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (188210132716071549/100000000000000000:ℚ) (25088848478862,25121800587169), powerIntervalFromScaled (1933936118290044681/1000000000000000000:ℚ) (26100155212670,26135909338601)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258)⟩,⟨powerIntervalFromScaled (1915935622719196101/1000000000000000000:ℚ) (25747547759668,25782318439596), powerIntervalFromScaled (1967302413738065943/1000000000000000000:ℚ) (26757707921061,26795314144745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537), powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433)⟩,⟨powerIntervalFromScaled (1655830512323596101/1000000000000000000:ℚ) (20824210944082,20846019171324), powerIntervalFromScaled (1703785837355565943/1000000000000000000:ℚ) (21707191719655,21731212340442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464)⟩,⟨powerIntervalFromScaled (1891142702629696101/1000000000000000000:ℚ) (25264346820355,25297781061950), powerIntervalFromScaled (1943226615958665943/1000000000000000000:ℚ) (26282729970860,26318995994478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445)⟩,⟨powerIntervalFromScaled (1923999166744417269/1000000000000000000:ℚ) (25905317282931,25940527144142), powerIntervalFromScaled (30868755081948427/15625000000000000:ℚ) (26922027640429,26960100329375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277)⟩,⟨powerIntervalFromScaled (1663289184064217269/1000000000000000000:ℚ) (20960790432687,20982937427498), powerIntervalFromScaled (26741671770748427/15625000000000000:ℚ) (21849682547870,21874065063869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1900183107306117269/1000000000000000000:ℚ) (25440208054876,25474127176494), powerIntervalFromScaled (61016140700199979/31250000000000000:ℚ) (26465689876110,26502470697857)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445), powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240)⟩,⟨powerIntervalFromScaled (1932056856113932833/1000000000000000000:ℚ) (26063272768344,26098923705842), powerIntervalFromScaled (1983892644146295739/1000000000000000000:ℚ) (27086550311196,27125091479395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379)⟩,⟨powerIntervalFromScaled (1670741776981932833/1000000000000000000:ℚ) (21097536945004,21120024397060), powerIntervalFromScaled (1719142316560195739/1000000000000000000:ℚ) (21992355825727,22017102032227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322)⟩,⟨powerIntervalFromScaled (1909222522091132833/1000000000000000000:ℚ) (25616430695219,25650837438186), powerIntervalFromScaled (1961805757254495739/1000000000000000000:ℚ) (26649033415677,26686331930604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980)⟩,⟨powerIntervalFromScaled (1940108669032278687/1000000000000000000:ℚ) (26221412449345,26257506349687), powerIntervalFromScaled (1992179347175943657/1000000000000000000:ℚ) (27251274121005,27290285773845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807)⟩,⟨powerIntervalFromScaled (1678188269634578687/1000000000000000000:ℚ) (21234448728785,21257278319779), powerIntervalFromScaled (1726811784158643657/1000000000000000000:ℚ) (22135209756537,22160321440683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1918260927981778687/1000000000000000000:ℚ) (25793013260761,25827910360994), powerIntervalFromScaled (1971094360225543657/1000000000000000000:ℚ) (26832759083330,26870578181099)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769)⟩,⟨powerIntervalFromScaled (243519322975627713/125000000000000000:ℚ) (26379734565967,26416273307273), powerIntervalFromScaled (1000230205587065417/500000000000000000:ℚ) (27416197264061,27455681398331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388)⟩,⟨powerIntervalFromScaled (210703580085015213/125000000000000000:ℚ) (21371524038957,21394697442599), powerIntervalFromScaled (867237686668015417/500000000000000000:ℚ) (22278242550740,22303721491541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466)⟩,⟨powerIntervalFromScaled (240912288258790213/125000000000000000:ℚ) (25969954277397,26005344465407), powerIntervalFromScaled (990191145571915417/500000000000000000:ℚ) (27016865379310,27055207944186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488)⟩,⟨powerIntervalFromScaled (1956194578838570353/1000000000000000000:ℚ) (26538237364796,26575222816753), powerIntervalFromScaled (401747162617678213/200000000000000000:ℚ) (27581317941081,27621276544976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707)⟩,⟨powerIntervalFromScaled (1693062868876070353/1000000000000000000:ℚ) (21508761137555,21532280019581), powerIntervalFromScaled (348426612282058213/200000000000000000:ℚ) (22421452425834,22447300394163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1936334637543870353/1000000000000000000:ℚ) (26147252277480,26183138278367), powerIntervalFromScaled (397933905986778213/200000000000000000:ℚ) (27201350810246,27240219721100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789)⟩,⟨powerIntervalFromScaled (982114316319304351/500000000000000000:ℚ) (26696919098896,26734353122766), powerIntervalFromScaled (1008502764985788249/500000000000000000:ℚ) (27746634359224,27787069412350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707), powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112)⟩,⟨powerIntervalFromScaled (850245466538904351/500000000000000000:ℚ) (21646158293642,21670024311820), powerIntervalFromScaled (874892412901938249/500000000000000000:ℚ) (22564837606309,22591056364910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269)⟩,⟨powerIntervalFromScaled (972684951841354351/500000000000000000:ℚ) (26324905799736,26361290333192), powerIntervalFromScaled (999478028309788249/500000000000000000:ℚ) (27386213889092,27425612019399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098)⟩,⟨powerIntervalFromScaled (1972256723809958111/1000000000000000000:ℚ) (26855778027773,26893662476393), powerIntervalFromScaled (1012634769490853279/500000000000000000:ℚ) (27912144732053,27953058205427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709)⟩,⟨powerIntervalFromScaled (1707912812238758111/1000000000000000000:ℚ) (21783713783261,21807928587394), powerIntervalFromScaled (878715322021403279/500000000000000000:ℚ) (22708396323581,22734987627073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1954404085860358111/1000000000000000000:ℚ) (26502913389212,26539799169520), powerIntervalFromScaled (1004120925661803279/500000000000000000:ℚ) (27571453135066,27611383352901)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098), powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616)⟩,⟨powerIntervalFromScaled (396055766211002247/200000000000000000:ℚ) (27014812417302,27053149135096), powerIntervalFromScaled (508381954345094103/250000000000000000:ℚ) (28077847279460,28119241135519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368)⟩,⟨powerIntervalFromScaled (343065697081722247/200000000000000000:ℚ) (21921425889352,21945991121286), powerIntervalFromScaled (441267623438894103/250000000000000000:ℚ) (22852126815927,22879092410807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472)⟩,⟨powerIntervalFromScaled (392687433108422247/200000000000000000:ℚ) (26681273597203,26718663333238), powerIntervalFromScaled (504381723566494103/250000000000000000:ℚ) (27757067073569,27797532241610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320)⟩,⟨powerIntervalFromScaled (1988294933173493717/1000000000000000000:ℚ) (27174020539683,27212811362663), powerIntervalFromScaled (2041780342532405893/1000000000000000000:ℚ) (28243740227629,28285616420234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721)⟩,⟨powerIntervalFromScaled (1722737931733293717/1000000000000000000:ℚ) (22059292901702,22084210195332), powerIntervalFromScaled (1772704352672505893/1000000000000000000:ℚ) (22996027328420,23023368953070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1972469124284693717/1000000000000000000:ℚ) (26859984981192,26897881376418), powerIntervalFromScaled (2026811165763805893/1000000000000000000:ℚ) (27943054236141,27984057211663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320), powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962)⟩,⟨powerIntervalFromScaled (1996305009061323729/1000000000000000000:ℚ) (27333400673386,27372647429159), powerIntervalFromScaled (2050027091904950117/1000000000000000000:ℚ) (28409821808981,28452182283417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165)⟩,⟨powerIntervalFromScaled (1730141130453723729/1000000000000000000:ℚ) (22197313116876,22222584098149), powerIntervalFromScaled (1780332198625250117/1000000000000000000:ℚ) (23140096112881,23167815497571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214)⟩,⟨powerIntervalFromScaled (1981499943735123729/1000000000000000000:ℚ) (27039046104779,27077451857252), powerIntervalFromScaled (2036094646230150117/1000000000000000000:ℚ) (28129413160386,28170956795261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073)⟩,⟨powerIntervalFromScaled (100215451885500491/50000000000000000:ℚ) (27492951103096,27532655610871), powerIntervalFromScaled (2058268043066320717/1000000000000000000:ℚ) (28576090262115,28618936955098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860)⟩,⟨powerIntervalFromScaled (86876903045255491/50000000000000000:ℚ) (22335484838152,22361111125076), powerIntervalFromScaled (1787954009545020717/1000000000000000000:ℚ) (23284331427793,23312430294685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (99526480281505491/50000000000000000:ℚ) (27218455537623,27257373339990), powerIntervalFromScaled (2045377316173320717/1000000000000000000:ℚ) (28316142389913,28358229530611)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41814451047742,42088505653959)⟩,⟨powerIntervalFromScaled (1006153499102787151/500000000000000000:ℚ) (27652670119660,27692834190254), powerIntervalFromScaled (2066503173685134767/1000000000000000000:ℚ) (28742543831754,28785878671439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860), powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731)⟩,⟨powerIntervalFromScaled (872464351257987151/500000000000000000:ℚ) (22473806375460,22499789578109), powerIntervalFromScaled (1795569763462334767/1000000000000000000:ℚ) (23428731538256,23457211601410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41814451047742,42088505653959), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708)⟩,⟨powerIntervalFromScaled (50507471743200639/25000000000000000:ℚ) (27812556020040,27853181455880), powerIntervalFromScaled (259341557691292271/125000000000000000:ℚ) (28909180768717,28953005674697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471)⟩,⟨powerIntervalFromScaled (43807825870193139/25000000000000000:ℚ) (22612276045329,22638617765848), powerIntervalFromScaled (225397429813329771/125000000000000000:ℚ) (23573294715936,23602157681314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708), powerIntervalFromScaled (793137395171/411159552000:ℚ) (42159001169255,42436904115185)⟩,⟨powerIntervalFromScaled (1014142315775316257/500000000000000000:ℚ) (27972607107262,28013695702395), powerIntervalFromScaled (1041477942234563441/500000000000000000:ℚ) (29075999329840,29120316213153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471), powerIntervalFromScaled (256532313121/137053184000:ℚ) (39466985438657,39715175399538)⟩,⟨powerIntervalFromScaled (879845518697016257/500000000000000000:ℚ) (22750892170826,22777594003438), powerIntervalFromScaled (905391506452213441/500000000000000000:ℚ) (23718019238984,23747266804455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (42159001169255,42436904115185), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034)⟩,⟨powerIntervalFromScaled (509066065759733271/250000000000000000:ℚ) (28132821690362,28174375230460), powerIntervalFromScaled (16729387363734469/8000000000000000:ℚ) (29242997777941,29287808541075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (39466985438657,39715175399538), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159)⟩,⟨powerIntervalFromScaled (441765672494783271/250000000000000000:ℚ) (22889653081485,22916716612495), powerIntervalFromScaled (14547043719834469/8000000000000000:ℚ) (23862903391995,23892537247339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034), powerIntervalFromScaled (265367940847/137053184000:ℚ) (42505088213016,42786869753683)⟩,⟨powerIntervalFromScaled (2044237743649995883/1000000000000000000:ℚ) (28293198084340,28335218346703), powerIntervalFromScaled (2099385047586175177/1000000000000000000:ℚ) (29410174381777,29455480918673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159), powerIntervalFromScaled (772563366733/411159552000:ℚ) (39800906327854,40052737009330)⟩,⟨powerIntervalFromScaled (1774427972357995883/1000000000000000000:ℚ) (23028557113261,23055983921067), powerIntervalFromScaled (1825971773150875177/1000000000000000000:ℚ) (24007945465947,24037967292863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (42505088213016,42786869753683), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339)⟩,⟨powerIntervalFromScaled (1026102526465865417/500000000000000000:ℚ) (28453734610108,28496223363675), powerIntervalFromScaled (263448842998290721/125000000000000000:ℚ) (29577527415984,29623331612044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772563366733/411159552000:ℚ) (39800906327854,40052737009330), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813)⟩,⟨powerIntervalFromScaled (890893432207765417/500000000000000000:ℚ) (23167602608480,23195394263573), powerIntervalFromScaled (229194614491715721/125000000000000000:ℚ) (24153143758142,24183555230248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339), powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417)⟩,⟨powerIntervalFromScaled (1025360295680175261/500000000000000000:ℚ) (28423802084099,28466203387518), powerIntervalFromScaled (2133426036764326619/1000000000000000000:ℚ) (30106364418638,30153750093472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631)⟩,⟨powerIntervalFromScaled (889846883481625261/500000000000000000:ℚ) (23128027136773,23155714826269), powerIntervalFromScaled (1858150398885726619/1000000000000000000:ℚ) (24625799890369,24657488364409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1022128866270925261/500000000000000000:ℚ) (28293600493278,28335621928358), powerIntervalFromScaled (2129048967673926619/1000000000000000000:ℚ) (30016561842798,30063678020822)⟩⟩])

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587)⟩,⟨powerIntervalFromScaled (16144802480514603/7812500000000000:ℚ) (28743181995643,28786518709487), powerIntervalFromScaled (429977220026791943/200000000000000000:ℚ) (30444818161243,30493222968903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147)⟩,⟨powerIntervalFromScaled (56071561459792787/31250000000000000:ℚ) (23404446184909,23432862048818), powerIntervalFromScaled (374673543597991943/200000000000000000:ℚ) (24919687522624,24952176570283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (32221976102063581/15625000000000000:ℚ) (28655658508289,28698738372866), powerIntervalFromScaled (429537505266851943/200000000000000000:ℚ) (30399542447102,30447810609757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1041161850286037231/500000000000000000:ℚ) (29063164345428,29107443327371), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (904430076377837231/500000000000000000:ℚ) (23681393857558,23710543972707), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1040074866362087231/500000000000000000:ℚ) (29019040638560,29063189386260), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T5Pack4Fast.wy smallRowParametersB9T5Pack4Fast.wz smallRowParametersB9T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4865408273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4569224273129/8000000000000:ℚ)):ℝ)*|v|^p+(((44607/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5180327273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4187575273129/8000000000000:ℚ)):ℝ)*|v|^p+(((45787/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
