-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_33_34_35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:27.586424+00:00
-- url     : https://prove2.me/submissions/82c667b5-7282-4cbb-8a82-f2667c41dcf3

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

def smallRowParametersB8T33Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9017426273129/8000000000000:ℚ),(7526738273129/8000000000000:ℚ),(-65651/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076)⟩,⟨powerIntervalFromScaled (821758127887231/500000000000000000:ℚ) (868172680,879909352), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076), powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656)⟩,⟨powerIntervalFromScaled (107892974145311771/125000000000000000:ℚ) (8067955549324,8070443036611), powerIntervalFromScaled (1075222377345685881/1000000000000000000:ℚ) (11114273431908,11115961990684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (89495040588561771/125000000000000000:ℚ) (6142204295686,6146504526696), powerIntervalFromScaled (1007063742795885881/1000000000000000000:ℚ) (10103057686154,10103206643160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (94887039840124271/125000000000000000:ℚ) (6689400520752,6693263595414), powerIntervalFromScaled (1051407110211585881/1000000000000000000:ℚ) (10757515097677,10758644702197)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656), powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697)⟩,⟨powerIntervalFromScaled (1043072312877831759/1000000000000000000:ℚ) (10633522773889,10634462074368), powerIntervalFromScaled (1083449390808529659/1000000000000000000:ℚ) (11238361071281,11240247938958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266)⟩,⟨powerIntervalFromScaled (878847091420931759/1000000000000000000:ℚ) (8282958487599,8285199369874), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (915311479565431759/1000000000000000000:ℚ) (8789010199214,8790639412752), powerIntervalFromScaled (980265810164829659/1000000000000000000:ℚ) (9713441904902,9713847433786)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697), powerIntervalFromScaled (1154074879/5139494400:ℚ) (379644194733,385357332813)⟩,⟨powerIntervalFromScaled (105982288631605459/100000000000000000:ℚ) (10883168306737,10884492864174), powerIntervalFromScaled (1079114723671175853/1000000000000000000:ℚ) (11172927668179,11174709717070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2090573089903,2105567492412)⟩,⟨powerIntervalFromScaled (88780187035615459/100000000000000000:ℚ) (8406356896427,8408452613662), powerIntervalFromScaled (915867896549475853/1000000000000000000:ℚ) (8796804956647,8798424415454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740)⟩,⟨powerIntervalFromScaled (91992554492335459/100000000000000000:ℚ) (8853713555393,8855261496479), powerIntervalFromScaled (952208201851875853/1000000000000000000:ℚ) (9310562440586,9311517524652)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (379644194733,385357332813), powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895)⟩,⟨powerIntervalFromScaled (1059352534073392109/1000000000000000000:ℚ) (10876133570336,10877447157830), powerIntervalFromScaled (1077856347462074121/1000000000000000000:ℚ) (11153954460042,11155706218534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2090573089903,2105567492412), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772)⟩,⟨powerIntervalFromScaled (880049034785692109/1000000000000000000:ℚ) (8299488111396,8301709700419), powerIntervalFromScaled (906763457945074121/1000000000000000000:ℚ) (8669535902029,8671313385552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (907149039790592109/1000000000000000000:ℚ) (8674914033255,8676684892921), powerIntervalFromScaled (938792849701674121/1000000000000000000:ℚ) (9119837505568,9121044097199)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895), powerIntervalFromScaled (2356559423/8565824000:ℚ) (592277527094,599970865955)⟩,⟨powerIntervalFromScaled (32986696328821177/31250000000000000:ℚ) (10819676615711,10820902402131), powerIntervalFromScaled (21468247954699939/20000000000000000:ℚ) (11087031616907,11088676905904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2444726767639,2460502420033)⟩,⟨powerIntervalFromScaled (27172535222327427/31250000000000000:ℚ) (8155056819990,8157445381535), powerIntervalFromScaled (17899599300169939/20000000000000000:ℚ) (8505685658417,8507662636895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (12954792221/25697472000:ℚ) (2231324377384,2246659775244)⟩,⟨powerIntervalFromScaled (6960198371823263/7812500000000000:ℚ) (8449257654274,8451302292793), powerIntervalFromScaled (18440251158305939/20000000000000000:ℚ) (8883028859003,8884539754267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (592277527094,599970865955), powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586)⟩,⟨powerIntervalFromScaled (1048546048499526221/1000000000000000000:ℚ) (10714901832169,10715965800297), powerIntervalFromScaled (1065861087887712827/1000000000000000000:ℚ) (10973604067391,10975070231794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2444726767639,2460502420033), powerIntervalFromScaled (232871063/428291200:ℚ) (2633141877395,2649235075378)⟩,⟨powerIntervalFromScaled (856293768120326221/1000000000000000000:ℚ) (7974726605619,7977318483385), powerIntervalFromScaled (880616163833212827/1000000000000000000:ℚ) (8307291102881,8309503567900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/25697472000:ℚ) (2231324377384,2246659775244), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2483710525591,2499557166406)⟩,⟨powerIntervalFromScaled (871261559017526221/1000000000000000000:ℚ) (8178878576086,8181239848972), powerIntervalFromScaled (901956402858712827/1000000000000000000:ℚ) (8602574786954,8604434340049)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (527943764841612769/500000000000000000:ℚ) (10824353844492,10825586888785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2633141877395,2649235075378), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (820069590730745347/1000000000000000000:ℚ) (7487428429732,7490540072303), powerIntervalFromScaled (432187906130362769/500000000000000000:ℚ) (8084759466390,8087227973090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2483710525591,2499557166406), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (820069590730745347/1000000000000000000:ℚ) (7487428429732,7490540072303), powerIntervalFromScaled (439659473720562769/500000000000000000:ℚ) (8289446411745,8291679726999)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864)⟩,⟨powerIntervalFromScaled (594081796071/625000000000:ℚ) (9286648171899,9287635101126), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718)⟩,⟨powerIntervalFromScaled (3667363801141/5000000000000:ℚ) (6362583957761,6366716205135), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952)⟩,⟨powerIntervalFromScaled (217121337439/312500000000:ℚ) (5879058093460,5883544006447), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421)⟩,⟨powerIntervalFromScaled (864463616122525879/1000000000000000000:ℚ) (8085957472023,8088424623621), powerIntervalFromScaled (1006847782323168241/1000000000000000000:ℚ) (10099901988075,10100046361366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718), powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063)⟩,⟨powerIntervalFromScaled (643553219158325879/1000000000000000000:ℚ) (5257498733303,5262354657719), powerIntervalFromScaled (790068473311568241/1000000000000000000:ℚ) (7091236156714,7094736974765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (554160587292125879/1000000000000000000:ℚ) (4227049195284,4232278916731), powerIntervalFromScaled (751363687730368241/1000000000000000000:ℚ) (6590232765069,6594179990029)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421), powerIntervalFromScaled (310303069/513949440:ℚ) (3312041924051,3328795906628)⟩,⟨powerIntervalFromScaled (848970370999114119/1000000000000000000:ℚ) (7875432795675,7878134135290), powerIntervalFromScaled (471770563117729509/500000000000000000:ℚ) (9187201373199,9188319779849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5501671535307,5516703133105)⟩,⟨powerIntervalFromScaled (630179648351414119/1000000000000000000:ℚ) (5098888956838,5103822878057), powerIntervalFromScaled (361299825508829509/500000000000000000:ℚ) (6225467117980,6229705194123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6698199348887,6710467551876)⟩,⟨powerIntervalFromScaled (510803206474314119/1000000000000000000:ℚ) (3753401279796,3758686354648), powerIntervalFromScaled (316525183299579509/500000000000000000:ℚ) (5132806588984,5137724418957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3312041924051,3328795906628), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809)⟩,⟨powerIntervalFromScaled (819311601612583649/1000000000000000000:ℚ) (7477335355208,7480457292334), powerIntervalFromScaled (185880400072181793/200000000000000000:ℚ) (8987069486892,8988447788916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5501671535307,5516703133105), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599)⟩,⟨powerIntervalFromScaled (605427476533583649/1000000000000000000:ℚ) (4809396971363,4814454829913), powerIntervalFromScaled (142087807847061793/200000000000000000:ℚ) (6073231755550,6077582248355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6698199348887,6710467551876), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556)⟩,⟨powerIntervalFromScaled (452922193237883649/1000000000000000000:ℚ) (3149461204392,3154690464965), powerIntervalFromScaled (118157251575461793/200000000000000000:ℚ) (4640683364762,4645802008663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4649207585944,4665495290686)⟩,⟨powerIntervalFromScaled (6193432463956899/7812500000000000:ℚ) (7126494461231,7129961907221), powerIntervalFromScaled (183740880676012551/200000000000000000:ℚ) (8836574884278,8838144419096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284)⟩,⟨powerIntervalFromScaled (9166083128541923/15625000000000000:ℚ) (4593128674840,4598262875086), powerIntervalFromScaled (140904327193332551/200000000000000000:ℚ) (5999583389015,6003986309815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556), powerIntervalFromScaled (159992501/171316480:ℚ) (8609106133749,8614995541396)⟩,⟨powerIntervalFromScaled (6215770786179423/15625000000000000:ℚ) (2606391362797,2611428534847), powerIntervalFromScaled (110316407095412551/200000000000000000:ℚ) (4198388677554,4203624005279)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4649207585944,4665495290686), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701)⟩,⟨powerIntervalFromScaled (384778575317684299/500000000000000000:ℚ) (6824295035043,6828040262957), powerIntervalFromScaled (113952884609688229/125000000000000000:ℚ) (8737394935965,8739088492705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (287042430331784299/500000000000000000:ℚ) (4450560093121,4455736665823), powerIntervalFromScaled (88135823911013229/125000000000000000:ℚ) (6006602649293,6011000628977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8609106133749,8614995541396), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (172862796258334299/500000000000000000:ℚ) (2123931412754,2128661754444), powerIntervalFromScaled (64454152762125729/125000000000000000:ℚ) (3805284843802,3810567856831)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935)⟩,⟨powerIntervalFromScaled (749911485674097241/1000000000000000000:ℚ) (6571660896740,6575623644084), powerIntervalFromScaled (908308497140304339/1000000000000000000:ℚ) (8691092568677,8692843473591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600)⟩,⟨powerIntervalFromScaled (568052962907597241/1000000000000000000:ℚ) (4382512412799,4387706911037), powerIntervalFromScaled (712344157554404339/1000000000000000000:ℚ) (6097003032725,6101336329170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561)⟩,⟨powerIntervalFromScaled (296521911011497241/1000000000000000000:ℚ) (1697778408545,1702106897614), powerIntervalFromScaled (483108688158204339/1000000000000000000:ℚ) (3460280392202,3465557339471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602)⟩,⟨powerIntervalFromScaled (73400164468646689/100000000000000000:ℚ) (6369277450206,6373404422161), powerIntervalFromScaled (454446357745041463/500000000000000000:ℚ) (8699248073976,8700988903438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245)⟩,⟨powerIntervalFromScaled (56876197382216689/100000000000000000:ℚ) (4390493869332,4395686343114), powerIntervalFromScaled (363241083949441463/500000000000000000:ℚ) (6274320262744,6278521125328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (25052235351276689/100000000000000000:ℚ) (1327663417819,1331518362938), powerIntervalFromScaled (227264012867191463/500000000000000000:ℚ) (3165763033024,3170995853213)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7593024758450,7602577693396)⟩,⟨powerIntervalFromScaled (770304121850402667/1000000000000000000:ℚ) (6833959728126,6837696364993), powerIntervalFromScaled (865442056749240119/1000000000000000000:ℚ) (8099311200500,8101763230051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851)⟩,⟨powerIntervalFromScaled (614515312904902667/1000000000000000000:ℚ) (4915066125947,4920081567044), powerIntervalFromScaled (699619249899240119/1000000000000000000:ℚ) (5938782442089,5943227668325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12575988884753,12589218178569)⟩,⟨powerIntervalFromScaled (271640073333102667/1000000000000000000:ℚ) (1494025415075,1498109428257), powerIntervalFromScaled (381841490019040119/1000000000000000000:ℚ) (2455197200975,2460153267550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7593024758450,7602577693396), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075)⟩,⟨powerIntervalFromScaled (767417063828539131/1000000000000000000:ℚ) (6796629332734,6800399044329), powerIntervalFromScaled (866633982964025999/1000000000000000000:ℚ) (8115587932698,8118021487431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222)⟩,⟨powerIntervalFromScaled (621847490813839131/1000000000000000000:ℚ) (5000845843139,5005824449484), powerIntervalFromScaled (710258275935925999/1000000000000000000:ℚ) (6070977783244,6075329899672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12575988884753,12589218178569), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979)⟩,⟨powerIntervalFromScaled (253476316738139131/1000000000000000000:ℚ) (1350560896316,1354449068930), powerIntervalFromScaled (368337570333725999/1000000000000000000:ℚ) (2329572886570,2334451419100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8579087478341,8585093277443)⟩,⟨powerIntervalFromScaled (191390931856744749/250000000000000000:ℚ) (6772699135068,6776489894197), powerIntervalFromScaled (217211922926895233/250000000000000000:ℚ) (8145845194737,8148244281781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236)⟩,⟨powerIntervalFromScaled (157746783961919749/250000000000000000:ℚ) (5108422299418,5113351730440), powerIntervalFromScaled (180673954969620233/250000000000000000:ℚ) (6226675745699,6230912907796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13857424864493,13878177967381)⟩,⟨powerIntervalFromScaled (59063814608294749/250000000000000000:ℚ) (1218826244457,1222515311280), powerIntervalFromScaled (88951559004270233/250000000000000000:ℚ) (2214869863172,2219669110393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8579087478341,8585093277443), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136)⟩,⟨powerIntervalFromScaled (764759625356757893/1000000000000000000:ℚ) (6762324864129,6766124710162), powerIntervalFromScaled (436047851841689943/500000000000000000:ℚ) (8190303479822,8192651629754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621)⟩,⟨powerIntervalFromScaled (641801742508257893/1000000000000000000:ℚ) (5236639498283,5241506077009), powerIntervalFromScaled (368475068880339943/500000000000000000:ℚ) (6406633722219,6410731067098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13857424864493,13878177967381), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (219993273799457893/1000000000000000000:ℚ) (1098404591511,1101893759576), powerIntervalFromScaled (172130982534089943/500000000000000000:ℚ) (2110827894766,2115547852022)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9630891884030,9632545956109)⟩,⟨powerIntervalFromScaled (765019595227598609/1000000000000000000:ℚ) (6765678366215,6769475277385), powerIntervalFromScaled (438194994574382923/500000000000000000:ℚ) (8249199663859,8251479802094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284)⟩,⟨powerIntervalFromScaled (654421657010098609/1000000000000000000:ℚ) (5387517592349,5392304447630), powerIntervalFromScaled (376596015807882923/500000000000000000:ℚ) (6613638445582,6617566001131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15206417414804,15235681789836)⟩,⟨powerIntervalFromScaled (204706011854898609/1000000000000000000:ℚ) (988861477049,992152334603), powerIntervalFromScaled (166859306233032923/500000000000000000:ℚ) (2017193678850,2021835985319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9630891884030,9632545956109), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218)⟩,⟨powerIntervalFromScaled (766274163923264469/1000000000000000000:ℚ) (6781869122406,6785651830488), powerIntervalFromScaled (55108875881914317/62500000000000000:ℚ) (8322788235226,8324982548355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948)⟩,⟨powerIntervalFromScaled (668897482450264469/1000000000000000000:ℚ) (5562234166683,5566921135623), powerIntervalFromScaled (48207999677045567/62500000000000000:ℚ) (6847214102986,6850938926019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15206417414804,15235681789836), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (190408456406464469/1000000000000000000:ℚ) (889748107337,892844517393), powerIntervalFromScaled (20261841314576817/62500000000000000:ℚ) (1933725011616,1938292838811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10745556159234,10749101160416)⟩,⟨powerIntervalFromScaled (384216781954960141/500000000000000000:ℚ) (6809765602713,6813523709034), powerIntervalFromScaled (22206161855123941/25000000000000000:ℚ) (8412498552445,8414586976492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878)⟩,⟨powerIntervalFromScaled (342623765031860141/500000000000000000:ℚ) (5761667038469,5766230377363), powerIntervalFromScaled (19783572992421441/25000000000000000:ℚ) (7107928219658,7111413269907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752)⟩,⟨powerIntervalFromScaled (88557489938160141/500000000000000000:ℚ) (800604953935,803512932956), powerIntervalFromScaled (7892181659921441/25000000000000000:ℚ) (1860194989330,1864692921618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10745556159234,10749101160416), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268)⟩,⟨powerIntervalFromScaled (385837910525182871/500000000000000000:ℚ) (6851718665998,6855439465659), powerIntervalFromScaled (896017364974306819/1000000000000000000:ℚ) (8520071268718,8522030912093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878), powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872)⟩,⟨powerIntervalFromScaled (351744737694982871/500000000000000000:ℚ) (5986766026801,5991177939800), powerIntervalFromScaled (813252746077906819/1000000000000000000:ℚ) (7396812205799,7400015571390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (82419695460532871/500000000000000000:ℚ) (720965812515,723693395076), powerIntervalFromScaled (308224296919506819/1000000000000000000:ℚ) (1796396219167,1800830127002)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11924718656145,11934351391290)⟩,⟨powerIntervalFromScaled (194003269877067689/250000000000000000:ℚ) (6907966977589,6911637180694), powerIntervalFromScaled (904899970738943459/1000000000000000000:ℚ) (8643558599560,8645368010027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309)⟩,⟨powerIntervalFromScaled (180910100851592689/250000000000000000:ℚ) (6238550970598,6242779133955), powerIntervalFromScaled (837072894315243459/1000000000000000000:ℚ) (7714958433702,7717832874651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761)⟩,⟨powerIntervalFromScaled (38398744190292689/250000000000000000:ℚ) (650362450394,652919541093), powerIntervalFromScaled (301812369321643459/1000000000000000000:ℚ) (1742144998022,1746521904569)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11924718656145,11934351391290), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12229913017211,12241211252790)⟩,⟨powerIntervalFromScaled (812566800343246203/1000000000000000000:ℚ) (7387713169371,7390925657479), powerIntervalFromScaled (879659001697401923/1000000000000000000:ℚ) (8294123078830,8296350935058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686)⟩,⟨powerIntervalFromScaled (768407715653646203/1000000000000000000:ℚ) (6809431465871,6813189867836), powerIntervalFromScaled (827572693562301923/1000000000000000000:ℚ) (7587567235101,7590575686697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18491321130808,18543536542127)⟩,⟨powerIntervalFromScaled (182334271409546203/1000000000000000000:ℚ) (835251126798,838233955378), powerIntervalFromScaled (261217274363901923/1000000000000000000:ℚ) (1411144766702,1415118187026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12229913017211,12241211252790), powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992)⟩,⟨powerIntervalFromScaled (408066018269191503/500000000000000000:ℚ) (7435044244085,7438209103745), powerIntervalFromScaled (88438517181307337/100000000000000000:ℚ) (8359206507697,8361358001102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643)⟩,⟨powerIntervalFromScaled (390195920786641503/500000000000000000:ℚ) (6964900008929,6968518330467), powerIntervalFromScaled (84047187217437337/100000000000000000:ℚ) (7760698127873,7763523713637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18491321130808,18543536542127), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (89034766792991503/500000000000000000:ℚ) (806906831493,809828582937), powerIntervalFromScaled (25824436045337337/100000000000000000:ℚ) (1387778724277,1391719718258)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12852847499764,12867653320911)⟩,⟨powerIntervalFromScaled (409989535133751791/500000000000000000:ℚ) (7486222870995,7489335744217), powerIntervalFromScaled (444696737788193773/500000000000000000:ℚ) (8428349478889,8430419050330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643), powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922)⟩,⟨powerIntervalFromScaled (396431825333201791/500000000000000000:ℚ) (7127862136395,7131328282828), powerIntervalFromScaled (426927837920993773/500000000000000000:ℚ) (7941626457719,7944255023342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19268671410832,19326732259958)⟩,⟨powerIntervalFromScaled (87035588181401791/500000000000000000:ℚ) (780614178153,783477993263), powerIntervalFromScaled (127769534199093773/500000000000000000:ℚ) (1366623021882,1370534169207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12852847499764,12867653320911), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13170604799467,13187253916703)⟩,⟨powerIntervalFromScaled (824109246083751873/1000000000000000000:ℚ) (7541290975655,7544347351120), powerIntervalFromScaled (223671284012120121/250000000000000000:ℚ) (8501598664745,8503580561813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364)⟩,⟨powerIntervalFromScaled (805825068517651873/1000000000000000000:ℚ) (7298472137742,7301773242046), powerIntervalFromScaled (216931469088570121/250000000000000000:ℚ) (8130507649828,8132924228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19268671410832,19326732259958), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (170340672747651873/1000000000000000000:ℚ) (756331346642,759140522815), powerIntervalFromScaled (63275686235420121/250000000000000000:ℚ) (1347658380307,1351542372052)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13170604799467,13187253916703), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13492566791478,13511119673378)⟩,⟨powerIntervalFromScaled (828523886548428609/1000000000000000000:ℚ) (7600292010194,7603287212894), powerIntervalFromScaled (450130678229199151/500000000000000000:ℚ) (8579002168341,8580890435157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222)⟩,⟨powerIntervalFromScaled (819277992564028609/1000000000000000000:ℚ) (7476887929934,7480010322965), powerIntervalFromScaled (441042109856749151/500000000000000000:ℚ) (8327500435127,8329689220617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042)⟩,⟨powerIntervalFromScaled (166879471382028609/1000000000000000000:ℚ) (734018498511,736776479944), powerIntervalFromScaled (125468357335999151/500000000000000000:ℚ) (1330867885112,1334727514321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13492566791478,13511119673378), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (453061660426212769/500000000000000000:ℚ) (8660609527095,8662397994027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (448466213459212769/500000000000000000:ℚ) (8532766763082,8534711079057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (124521140369912769/500000000000000000:ℚ) (1316237116052,1320075268191)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T33Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T33Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (699688308701302759/1000000000000000000:ℚ) (5939637578038,5944082215441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (840917902363202759/1000000000000000000:ℚ) (7766706617848,7769525757079)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (56383279821786771/125000000000000000:ℚ) (3130653231679,3135878234795), powerIntervalFromScaled (9813760078026827/15625000000000000:ℚ) (5074133962213,5079079423431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634)⟩,⟨powerIntervalFromScaled (96172458233086771/125000000000000000:ℚ) (6821999279392,6825746545142), powerIntervalFromScaled (3631268828135613/3906250000000000:ℚ) (8989930480387,8991305111760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (70065316823661771/125000000000000000:ℚ) (4298023647315,4303238288587), powerIntervalFromScaled (23695892564425529/31250000000000000:ℚ) (6678762643600,6682634846742)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343)⟩,⟨powerIntervalFromScaled (107245727879938207/200000000000000000:ℚ) (4029012658141,4034275316973), powerIntervalFromScaled (613293162924516351/1000000000000000000:ℚ) (4900813543286,4905834897428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939)⟩,⟨powerIntervalFromScaled (172007936508018207/200000000000000000:ℚ) (8025666340629,8028201372628), powerIntervalFromScaled (931048679836416351/1000000000000000000:ℚ) (9010305980123,9011654432022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (126478396727238207/200000000000000000:ℚ) (5125021524415,5129943076309), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238)⟩,⟨powerIntervalFromScaled (281999775107570491/500000000000000000:ℚ) (4336970265640,4342175915030), powerIntervalFromScaled (600684455895827123/1000000000000000000:ℚ) (4754534928292,4759613499755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1471508154675,1484440667221)⟩,⟨powerIntervalFromScaled (444961520558420491/500000000000000000:ℚ) (8435670948070,8437731797139), powerIntervalFromScaled (924091566984027123/1000000000000000000:ℚ) (8912262014829,8913735829920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (326393833119720491/500000000000000000:ℚ) (5367906473474,5372704037744), powerIntervalFromScaled (696894110512527123/1000000000000000000:ℚ) (5905068730140,5909537030081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (600782508239185881/1000000000000000000:ℚ) (4755667084914,4760745238083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1471508154675,1484440667221), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (55863864213020377/62500000000000000:ℚ) (8489634815055,8491631094103), powerIntervalFromScaled (926379222870585881/1000000000000000000:ℚ) (8944463853654,8945896663860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (40446223294426627/62500000000000000:ℚ) (5300291722149,5305125417853), powerIntervalFromScaled (689632515455685881/1000000000000000000:ℚ) (5815528193783,5820056430193)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188)⟩,⟨powerIntervalFromScaled (565888049228731759/1000000000000000000:ℚ) (4358169895450,4363370439010), powerIntervalFromScaled (119676370773955327/200000000000000000:ℚ) (4727972431531,4733060705707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (232871063/513949440:ℚ) (1766311641398,1780349963557)⟩,⟨powerIntervalFromScaled (894738997091831759/1000000000000000000:ℚ) (8502345254045,8504326252823), powerIntervalFromScaled (185147399109615327/200000000000000000:ℚ) (8935419951769,8936864295033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (638452310254031759/1000000000000000000:ℚ) (5196822091753,5201708676613), powerIntervalFromScaled (135875627576795327/200000000000000000:ℚ) (5689819964864,5694429002143)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5136331616915,5151981255310)⟩,⟨powerIntervalFromScaled (142861334812293289/250000000000000000:ℚ) (4420742280012,4425926892707), powerIntervalFromScaled (588010524951530887/1000000000000000000:ℚ) (4608912341201,4614041456210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1766311641398,1780349963557), powerIntervalFromScaled (232871063/503872000:ℚ) (1844597889696,1858890271089)⟩,⟨powerIntervalFromScaled (225188609417818289/250000000000000000:ℚ) (8585857236840,8587737163090), powerIntervalFromScaled (916687886513030887/1000000000000000000:ℚ) (8808296026046,8809901086319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4453510456265,4469990237214)⟩,⟨powerIntervalFromScaled (159911110264693289/250000000000000000:ℚ) (5210982957729,5215862477501), powerIntervalFromScaled (660655712540130887/1000000000000000000:ℚ) (5462544760302,5467289703220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5136331616915,5151981255310), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942)⟩,⟨powerIntervalFromScaled (284591636414902969/500000000000000000:ℚ) (4395238666502,4400429926917), powerIntervalFromScaled (585212371522029659/1000000000000000000:ℚ) (4576954250456,4582093581060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/503872000:ℚ) (1844597889696,1858890271089), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266)⟩,⟨powerIntervalFromScaled (449419954498702969/500000000000000000:ℚ) (8559250114576,8561162369779), powerIntervalFromScaled (914385744243929659/1000000000000000000:ℚ) (8776046535789,8777691950714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4453510456265,4469990237214), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (316446394463552969/500000000000000000:ℚ) (5130942969916,5135861692400), powerIntervalFromScaled (653494487587029659/1000000000000000000:ℚ) (5376386966543,5381179912491)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5305044339133,5320422798975)⟩,⟨powerIntervalFromScaled (56631633969985459/100000000000000000:ℚ) (4362982254740,4368181618624), powerIntervalFromScaled (72727284315161529/125000000000000000:ℚ) (4538283798347,4543435061682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266), powerIntervalFromScaled (12342166339/25697472000:ℚ) (2006721834976,2021492648486)⟩,⟨powerIntervalFromScaled (89620935474875459/100000000000000000:ℚ) (8522734426318,8524690856683), powerIntervalFromScaled (113922100400336529/125000000000000000:ℚ) (8733952004625,8735649837768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4713254820519,4729471423106)⟩,⟨powerIntervalFromScaled (62541147728675459/100000000000000000:ℚ) (5042709405133,5047669265700), powerIntervalFromScaled (80701471927699029/125000000000000000:ℚ) (5282048445171,5286891678169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5305044339133,5320422798975), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405)⟩,⟨powerIntervalFromScaled (140713013179755467/250000000000000000:ℚ) (4324104747637,4329313423137), powerIntervalFromScaled (577836696999075853/1000000000000000000:ℚ) (4493051666436,4498216286770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/25697472000:ℚ) (2006721834976,2021492648486), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2090573089903,2105567492412)⟩,⟨powerIntervalFromScaled (223217437804580467/250000000000000000:ℚ) (8476446957436,8478459061849), powerIntervalFromScaled (907668947414775853/1000000000000000000:ℚ) (8682167413172,8683929331800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4713254820519,4729471423106), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551)⟩,⟨powerIntervalFromScaled (154301914251105467/250000000000000000:ℚ) (4946509829613,4951512015935), powerIntervalFromScaled (637015648860475853/1000000000000000000:ℚ) (5179772650801,5184667668415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5476723977183,5491801382413)⟩,⟨powerIntervalFromScaled (558798465621592109/1000000000000000000:ℚ) (4278753087689,4283971991015), powerIntervalFromScaled (14331919008272977/25000000000000000:ℚ) (4441424553272,4446603619817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2090573089903,2105567492412), powerIntervalFromScaled (2561581693/5139494400:ℚ) (2176292732541,2191499791404)⟩,⟨powerIntervalFromScaled (888828624722492109/1000000000000000000:ℚ) (8420542378949,8422621241263), powerIntervalFromScaled (22581768229292977/25000000000000000:ℚ) (8620866813673,8622704021470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551), powerIntervalFromScaled (18693022417/25697472000:ℚ) (4981018839266,4996895798379)⟩,⟨powerIntervalFromScaled (608289024024992109/1000000000000000000:ℚ) (4842591784475,4847636673625), powerIntervalFromScaled (15692871089515477/25000000000000000:ℚ) (5069823691967,5074771144804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5476723977183,5491801382413), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444)⟩,⟨powerIntervalFromScaled (554164266442609567/1000000000000000000:ℚ) (4227090132707,4232319845947), powerIntervalFromScaled (568148369217074121/1000000000000000000:ℚ) (4383586151922,4388780379025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/5139494400:ℚ) (2176292732541,2191499791404), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772)⟩,⟨powerIntervalFromScaled (884094144709809567/1000000000000000000:ℚ) (8355194193974,8357350416132), powerIntervalFromScaled (898191493681274121/1000000000000000000:ℚ) (8550244665202,8552167835616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/25697472000:ℚ) (4981018839266,4996895798379), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (598663912696009567/1000000000000000000:ℚ) (4731223707150,4736310805185), powerIntervalFromScaled (617718883008774121/1000000000000000000:ℚ) (4952487522780,4957487156757)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5739824333809,5754393023107)⟩,⟨powerIntervalFromScaled (16879127087721177/31250000000000000:ℚ) (4071866414930,4077123108158), powerIntervalFromScaled (11300015959119939/20000000000000000:ℚ) (4348205874240,4353408836070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2444726767639,2460502420033)⟩,⟨powerIntervalFromScaled (27172535222327427/31250000000000000:ℚ) (8155056819990,8157445381535), powerIntervalFromScaled (17899599300169939/20000000000000000:ℚ) (8505685658417,8507662636895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5397785816136,5413004739871)⟩,⟨powerIntervalFromScaled (17945965472833677/31250000000000000:ℚ) (4452664040588,4457840035133), powerIntervalFromScaled (12191533289763939/20000000000000000:ℚ) (4857552206520,4862591143648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5739824333809,5754393023107), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007)⟩,⟨powerIntervalFromScaled (527902506657426221/1000000000000000000:ℚ) (3938082321040,3943355461882), powerIntervalFromScaled (551106407216212827/1000000000000000000:ℚ) (4193108787336,4198345117277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2444726767639,2460502420033), powerIntervalFromScaled (232871063/428291200:ℚ) (2633141877395,2649235075378)⟩,⟨powerIntervalFromScaled (856293768120326221/1000000000000000000:ℚ) (7974726605619,7977318483385), powerIntervalFromScaled (880616163833212827/1000000000000000000:ℚ) (8307291102881,8309503567900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5397785816136,5413004739871), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059)⟩,⟨powerIntervalFromScaled (551172906052226221/1000000000000000000:ℚ) (4193846857005,4199083047421), powerIntervalFromScaled (585310258983512827/1000000000000000000:ℚ) (4578071055651,4583210034650)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (267897151482062769/500000000000000000:ℚ) (4024253119963,4029516401112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2633141877395,2649235075378), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (820069590730745347/1000000000000000000:ℚ) (7487428429732,7490540072303), powerIntervalFromScaled (432187906130362769/500000000000000000:ℚ) (8084759466390,8087227973090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (279556704417212769/500000000000000000:ℚ) (4282271291798,4287489426287)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680)⟩,⟨powerIntervalFromScaled (105218324883/250000000000:ℚ) (2829721851041,2834855964704), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718)⟩,⟨powerIntervalFromScaled (3667363801141/5000000000000:ℚ) (6362583957761,6366716205135), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408)⟩,⟨powerIntervalFromScaled (230079020787/625000000000:ℚ) (2327625248284,2332502503449), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7460498285991,7470485097273)⟩,⟨powerIntervalFromScaled (392510723337325879/1000000000000000000:ℚ) (2555906054261,2560917582940), powerIntervalFromScaled (45132880353404541/100000000000000000:ℚ) (3133311874585,3138537489349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4418804513011,4435314310486)⟩,⟨powerIntervalFromScaled (696027802016025879/1000000000000000000:ℚ) (5894363956367,5898839524971), powerIntervalFromScaled (76448384716174541/100000000000000000:ℚ) (6758768012851,6762570969103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8285994405851,8293111248623)⟩,⟨powerIntervalFromScaled (310248108202325879/1000000000000000000:ℚ) (1813627940875,1818079457676), powerIntervalFromScaled (39841541381894541/100000000000000000:ℚ) (2612185909183,2617225934102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7460498285991,7470485097273), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (368045948810670341/1000000000000000000:ℚ) (2326882952701,2331759720413), powerIntervalFromScaled (436556177953368241/1000000000000000000:ℚ) (2984839175045,2990025588456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4418804513011,4435314310486), powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063)⟩,⟨powerIntervalFromScaled (660528452880170341/1000000000000000000:ℚ) (5461009924184,5465755739393), powerIntervalFromScaled (740725555251368241/1000000000000000000:ℚ) (6454566978153,6458625849875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8285994405851,8293111248623), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (254147740288170341/1000000000000000000:ℚ) (1355782544697,1359678216154), powerIntervalFromScaled (354006565967368241/1000000000000000000:ℚ) (2198547103051,2203334383864)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801)⟩,⟨powerIntervalFromScaled (350707838181814119/1000000000000000000:ℚ) (2168726884782,2173491853431), powerIntervalFromScaled (214691710714629509/500000000000000000:ℚ) (2913571446722,2918735306660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5501671535307,5516703133105)⟩,⟨powerIntervalFromScaled (630179648351414119/1000000000000000000:ℚ) (5098888956838,5103822878057), powerIntervalFromScaled (361299825508829509/500000000000000000:ℚ) (6225467117980,6229705194123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9787175196991,9788136631628)⟩,⟨powerIntervalFromScaled (203036298499114119/1000000000000000000:ℚ) (977117830478,980386424327), powerIntervalFromScaled (157525615425629509/500000000000000000:ℚ) (1854730461882,1859223035022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801), powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731)⟩,⟨powerIntervalFromScaled (340965333920383649/1000000000000000000:ℚ) (2081407519314,2086103734182), powerIntervalFromScaled (86033784738101793/200000000000000000:ℚ) (2921349673292,2926516115379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5501671535307,5516703133105), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599)⟩,⟨powerIntervalFromScaled (605427476533583649/1000000000000000000:ℚ) (4809396971363,4814454829913), powerIntervalFromScaled (142087807847061793/200000000000000000:ℚ) (6073231755550,6077582248355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9787175196991,9788136631628), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (157088799484883649/1000000000000000000:ℚ) (672054504406,674665098319), powerIntervalFromScaled (56377734613381793/200000000000000000:ℚ) (1576956288092,1581144341243)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710)⟩,⟨powerIntervalFromScaled (2649982005344399/7812500000000000:ℚ) (2065686037576,2070369320660), powerIntervalFromScaled (87842991380492551/200000000000000000:ℚ) (3011393741814,3016587930537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284)⟩,⟨powerIntervalFromScaled (9166083128541923/15625000000000000:ℚ) (4593128674840,4598262875086), powerIntervalFromScaled (140904327193332551/200000000000000000:ℚ) (5999583389015,6003986309815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728)⟩,⟨powerIntervalFromScaled (184521210716334299/500000000000000000:ℚ) (2336078508119,2340961290434), powerIntervalFromScaled (212061604841550539/500000000000000000:ℚ) (2861652060654,2866797916920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7038385034041,7049681420586)⟩,⟨powerIntervalFromScaled (303597187773434299/500000000000000000:ℚ) (4829885053414,4834934945861), powerIntervalFromScaled (336212901109900539/500000000000000000:ℚ) (5605084368828,5609745627767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589)⟩,⟨powerIntervalFromScaled (63275760223284299/500000000000000000:ℚ) (490301709411,492429192082), powerIntervalFromScaled (101035933548650539/500000000000000000:ℚ) (970354798997,973610479448)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (93953561889460743/250000000000000000:ℚ) (2398870685449,2403793159058), powerIntervalFromScaled (54209632120213229/125000000000000000:ℚ) (2956167495774,2961345132891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7038385034041,7049681420586), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (151043378926185743/250000000000000000:ℚ) (4794873291772,4799936721520), powerIntervalFromScaled (84088166508475729/125000000000000000:ℚ) (5608483578875,5613142778125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (28166593987310743/250000000000000000:ℚ) (413844886364,415741804789), powerIntervalFromScaled (23981776940238229/125000000000000000:ℚ) (899620036726,902736498966)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868)⟩,⟨powerIntervalFromScaled (384762580380797241/1000000000000000000:ℚ) (2482643208375,2487614968244), powerIntervalFromScaled (445419505577295679/1000000000000000000:ℚ) (3073648497605,3078859601466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7710954270411,7720112260041)⟩,⟨powerIntervalFromScaled (602813650463497241/1000000000000000000:ℚ) (4779138623053,4784208017257), powerIntervalFromScaled (674654974973495679/1000000000000000000:ℚ) (5632210135988,5636854876327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191)⟩,⟨powerIntervalFromScaled (100394740748497241/1000000000000000000:ℚ) (349768110947,351456208413), powerIntervalFromScaled (183280146709495679/1000000000000000000:ℚ) (841579166798,844575440536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182)⟩,⟨powerIntervalFromScaled (395852826498166031/1000000000000000000:ℚ) (2587713577424,2592741427526), powerIntervalFromScaled (459377340516604339/1000000000000000000:ℚ) (3215151793408,3220394664572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7710954270411,7720112260041), powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600)⟩,⟨powerIntervalFromScaled (603142392956366031/1000000000000000000:ℚ) (4782940931398,4788008891086), powerIntervalFromScaled (678298852066404339/1000000000000000000:ℚ) (5676639347956,5681256627933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (89764579327866031/1000000000000000000:ℚ) (297083092248,298586902401), powerIntervalFromScaled (176374541346604339/1000000000000000000:ℚ) (795727359568,798624629884)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620)⟩,⟨powerIntervalFromScaled (40912875478466689/100000000000000000:ℚ) (2715276959295,2720364690665), powerIntervalFromScaled (475640712701443701/1000000000000000000:ℚ) (3382531696783,3387800623785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600), powerIntervalFromScaled (232871063/251936000:ℚ) (8417001371737,8423627330595)⟩,⟨powerIntervalFromScaled (60518588968716689/100000000000000000:ℚ) (4806597779560,4811656716768), powerIntervalFromScaled (683659845213343701/1000000000000000000:ℚ) (5742204268093,5746780113936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459)⟩,⟨powerIntervalFromScaled (8080237410076689/100000000000000000:ℚ) (254825289012,256171626589), powerIntervalFromScaled (171161019658843701/1000000000000000000:ℚ) (761650480793,764471720317)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10504796235270,10507169567845)⟩,⟨powerIntervalFromScaled (43703866905484789/100000000000000000:ℚ) (2989652562103,2994840409989), powerIntervalFromScaled (94496734878895301/200000000000000000:ℚ) (3349831460934,3355096251367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8417001371737,8423627330595), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8598774183794,8604703705369)⟩,⟨powerIntervalFromScaled (62728525530244789/100000000000000000:ℚ) (5064763286409,5069713070761), powerIntervalFromScaled (133804931933975301/200000000000000000:ℚ) (5563776891966,5568462943474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162)⟩,⟨powerIntervalFromScaled (9738144042314789/100000000000000000:ℚ) (334560333463,336196492189), powerIntervalFromScaled (29185401018455301/200000000000000000:ℚ) (603547790714,605985816134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10504796235270,10507169567845), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172)⟩,⟨powerIntervalFromScaled (222869742484232971/500000000000000000:ℚ) (3076869930910,3082081860459), powerIntervalFromScaled (240990118470791463/500000000000000000:ℚ) (3448496546929,3453772441327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8598774183794,8604703705369), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245)⟩,⟨powerIntervalFromScaled (315022792730582971/500000000000000000:ℚ) (5097306728374,5102241392347), powerIntervalFromScaled (336291221044591463/500000000000000000:ℚ) (5606989101033,5611649206199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (47304945580882971/500000000000000000:ℚ) (320761815911,322349987975), powerIntervalFromScaled (72088237168241463/500000000000000000:ℚ) (593015636397,595426168577)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10751897060571,10755473258562)⟩,⟨powerIntervalFromScaled (455014565333802667/1000000000000000000:ℚ) (3170707427892,3175941303866), powerIntervalFromScaled (492049894699338879/1000000000000000000:ℚ) (3554094193612,3559377483440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8968660546081,8973119313990)⟩,⟨powerIntervalFromScaled (633249959791002667/1000000000000000000:ℚ) (5135167417202,5140084115149), powerIntervalFromScaled (676579759684738879/1000000000000000000:ℚ) (5655665050451,5660295356433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441)⟩,⟨powerIntervalFromScaled (92270843945902667/1000000000000000000:ℚ) (309259774256,310807293781), powerIntervalFromScaled (142859660877238879/1000000000000000000:ℚ) (585131495022,587521270369)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10751897060571,10755473258562), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10876614367569,10880807657530)⟩,⟨powerIntervalFromScaled (232433489876662041/500000000000000000:ℚ) (3271351300991,3276604284698), powerIntervalFromScaled (502695471990740119/1000000000000000000:ℚ) (3666814213253,3672100428436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8968660546081,8973119313990), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851)⟩,⟨powerIntervalFromScaled (318450583610612041/500000000000000000:ℚ) (5178414809043,5183310494795), powerIntervalFromScaled (681019123439740119/1000000000000000000:ℚ) (5709878664183,5714475073408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (45183562442812041/500000000000000000:ℚ) (299996496540,301510829008), powerIntervalFromScaled (141979160216540119/1000000000000000000:ℚ) (579878232260,582254092393)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10876614367569,10880807657530), powerIntervalFromScaled (53696513513/51394944000:ℚ) (11002110593712,11006931484177)⟩,⟨powerIntervalFromScaled (475299735018339131/1000000000000000000:ℚ) (3378995079924,3384263581518), powerIntervalFromScaled (513919736040726683/1000000000000000000:ℚ) (3786853111721,3792136974265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9347026950994,9349909471041)⟩,⟨powerIntervalFromScaled (641001936331939131/1000000000000000000:ℚ) (5227122872588,5231994272553), powerIntervalFromScaled (685902989924526683/1000000000000000000:ℚ) (5769708086534,5774266230620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943)⟩,⟨powerIntervalFromScaled (88901498941739131/1000000000000000000:ℚ) (292925572237,294414295310), powerIntervalFromScaled (141537512351826683/1000000000000000000:ℚ) (577248879649,579617749276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (11002110593712,11006931484177), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219)⟩,⟨powerIntervalFromScaled (243157888934526477/500000000000000000:ℚ) (3493839324477,3499118955107), powerIntervalFromScaled (525725399437825999/1000000000000000000:ℚ) (3914413849347,3919689226911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9347026950994,9349909471041), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222)⟩,⟨powerIntervalFromScaled (322777469034376477/500000000000000000:ℚ) (5281370137643,5286213723507), powerIntervalFromScaled (691233763709625999/1000000000000000000:ℚ) (5835235708217,5839750921585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (43938336330376477/500000000000000000:ℚ) (288012910052,289483696027), powerIntervalFromScaled (141537204214325999/1000000000000000000:ℚ) (577247046463,579615911210)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219), powerIntervalFromScaled (108238523971/102789888000:ℚ) (11191817020209,11197599127633)⟩,⟨powerIntervalFromScaled (126078285601994749/250000000000000000:ℚ) (3684039435701,3689325655784), powerIntervalFromScaled (131380886178760673/250000000000000000:ℚ) (3912221654910,3917497229263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222), powerIntervalFromScaled (50533020671/51394944000:ℚ) (9636385121843,9638015042660)⟩,⟨powerIntervalFromScaled (165067887726319749/250000000000000000:ℚ) (5457911928850,5462659502852), powerIntervalFromScaled (171105555474760673/250000000000000000:ℚ) (5751547343190,5756117196885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272)⟩,⟨powerIntervalFromScaled (24950023761019749/250000000000000000:ℚ) (346750195023,348428062594), powerIntervalFromScaled (32347273556585673/250000000000000000:ℚ) (506420507302,508594308435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (108238523971/102789888000:ℚ) (11191817020209,11197599127633), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11255442752956,11261550576023)⟩,⟨powerIntervalFromScaled (255177375513225719/500000000000000000:ℚ) (3748595389642,3753880603582), powerIntervalFromScaled (531772068133815091/1000000000000000000:ℚ) (3980260906272,3985529555643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50533020671/51394944000:ℚ) (9636385121843,9638015042660), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9733903855612,9735102668971)⟩,⟨powerIntervalFromScaled (331499770865825719/500000000000000000:ℚ) (5490837135923,5495565888809), powerIntervalFromScaled (687315257970415091/1000000000000000000:ℚ) (5787045482709,5791592371525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451)⟩,⟨powerIntervalFromScaled (49866025091825719/500000000000000000:ℚ) (346405381900,348082078248), powerIntervalFromScaled (129611813996215091/1000000000000000000:ℚ) (507692587166,509870011942)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11255442752956,11261550576023), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11319263766798,11325699971167)⟩,⟨powerIntervalFromScaled (129135993065238787/250000000000000000:ℚ) (3815093104706,3820375613376), powerIntervalFromScaled (269083625283160891/500000000000000000:ℚ) (4050277868928,4055537648828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9733903855612,9735102668971), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9831956372732,9832717241071)⟩,⟨powerIntervalFromScaled (166460561317638787/250000000000000000:ℚ) (5525213035979,5529921836177), powerIntervalFromScaled (345160570150360891/500000000000000000:ℚ) (5824000939716,5828523588925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361)⟩,⟨powerIntervalFromScaled (24943969260388787/250000000000000000:ℚ) (346627459428,348304910161), powerIntervalFromScaled (64973019247610891/500000000000000000:ℚ) (509603416073,511786275408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11319263766798,11325699971167), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11383280152926,11390047410637)⟩,⟨powerIntervalFromScaled (261440576065731803/500000000000000000:ℚ) (3883560238216,3888838222811), powerIntervalFromScaled (136177353432995233/250000000000000000:ℚ) (4122300023974,4127548867476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9831956372732,9832717241071), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236)⟩,⟨powerIntervalFromScaled (334399986935781803/500000000000000000:ℚ) (5561051428444,5565739100321), powerIntervalFromScaled (173360038284645233/250000000000000000:ℚ) (5862425376105,5866922465386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (49965946080831803/500000000000000000:ℚ) (347418375513,349098511281), powerIntervalFromScaled (32598015463495233/250000000000000000:ℚ) (512156934907,514347040566)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11383280152926,11390047410637), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11447492002338,11454592991801)⟩,⟨powerIntervalFromScaled (529366633490257893/1000000000000000000:ℚ) (3954024821188,3959296340235), powerIntervalFromScaled (551398876400866783/1000000000000000000:ℚ) (4196355204039,4201590918882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029528958119,10029664612770)⟩,⟨powerIntervalFromScaled (671859471393357893/1000000000000000000:ℚ) (5598199515400,5602864937024), powerIntervalFromScaled (696672577936666783/1000000000000000000:ℚ) (5902330722100,5906800883833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530)⟩,⟨powerIntervalFromScaled (100200409017357893/1000000000000000000:ℚ) (348780943844,350465699233), powerIntervalFromScaled (130950175346166783/1000000000000000000:ℚ) (515357825781,517556988979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11447492002338,11454592991801), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11511899405838,11519336811823)⟩,⟨powerIntervalFromScaled (536000756085302869/1000000000000000000:ℚ) (4026515250458,4031778236837), powerIntervalFromScaled (279117977226513073/500000000000000000:ℚ) (4272471585778,4277691851480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029528958119,10029664612770), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10128726966772,10129321259282)⟩,⟨powerIntervalFromScaled (675002311339402869/1000000000000000000:ℚ) (5636440417599,5641082564929), powerIntervalFromScaled (350016129437463073/500000000000000000:ℚ) (5943897194009,5948338895671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934)⟩,⟨powerIntervalFromScaled (100581738074202869/1000000000000000000:ℚ) (350718848618,352410161034), powerIntervalFromScaled (65810333723913073/500000000000000000:ℚ) (519211511845,521421541830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11511899405838,11519336811823), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11576502454038,11584278967664)⟩,⟨powerIntervalFromScaled (542783856621493509/1000000000000000000:ℚ) (4101060280874,4106312538837), powerIntervalFromScaled (141305240233712533/250000000000000000:ℚ) (4350677682427,4355880047402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10128726966772,10129321259282), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10228453648640,10229513536369)⟩,⟨powerIntervalFromScaled (678260399750993509/1000000000000000000:ℚ) (5676169932164,5680787504888), powerIntervalFromScaled (175884551210362533/250000000000000000:ℚ) (5987370954861,5991782444349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373)⟩,⟨powerIntervalFromScaled (101076186850593509/1000000000000000000:ℚ) (353236646482,354936454999), powerIntervalFromScaled (33100955973012533/250000000000000000:ℚ) (523724155300,525946857895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11576502454038,11584278967664), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083)⟩,⟨powerIntervalFromScaled (549716268819871397/1000000000000000000:ℚ) (4177689017558,4182928219756), powerIntervalFromScaled (286177103056839943/500000000000000000:ℚ) (4431002336443,4436184215126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10228453648640,10229513536369), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621)⟩,⟨powerIntervalFromScaled (681634034266071397/1000000000000000000:ℚ) (5717400784117,5721992431663), powerIntervalFromScaled (353579543326739943/500000000000000000:ℚ) (6032374355595,6036754092790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (101684059976271397/1000000000000000000:ℚ) (356339765703,358050009888), powerIntervalFromScaled (66649963861739943/500000000000000000:ℚ) (528902653668,531139829794)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11706295846041,11714758673641)⟩,⟨powerIntervalFromScaled (556798323474398609/1000000000000000000:ℚ) (4256430908238,4261654592751), powerIntervalFromScaled (579635997531310169/1000000000000000000:ℚ) (4513474712225,4518633382203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621), powerIntervalFromScaled (698613189/685265920:ℚ) (10429494741914,10431506810968)⟩,⟨powerIntervalFromScaled (685123509741698609/1000000000000000000:ℚ) (5760145979222,5764710298965), powerIntervalFromScaled (710895178108610169/1000000000000000000:ℚ) (6078920608262,6083266997831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899)⟩,⟨powerIntervalFromScaled (102405659248598609/1000000000000000000:ℚ) (360034502633,361757121327), powerIntervalFromScaled (134309259351410169/1000000000000000000:ℚ) (534754634400,537008078560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11706295846041,11714758673641), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11771486370120,11780296416696)⟩,⟨powerIntervalFromScaled (14100758712729513/25000000000000000:ℚ) (4337315735698,4342521303074), powerIntervalFromScaled (587066640056024791/1000000000000000000:ℚ) (4598124288942,4603256888092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10429494741914,10431506810968), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10530810004353,10533308718696)⟩,⟨powerIntervalFromScaled (17218227957729513/25000000000000000:ℚ) (5804418803055,5808954338511), powerIntervalFromScaled (714746750468724791/1000000000000000000:ℚ) (6127023191800,6131334581433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899)⟩,⟨powerIntervalFromScaled (2581032092222013/25000000000000000:ℚ) (364328015574,366064945627), powerIntervalFromScaled (135432096600824791/1000000000000000000:ℚ) (541288447878,543559946603)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11771486370120,11780296416696), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11836872899452,11846032881408)⟩,⟨powerIntervalFromScaled (57141266903141831/100000000000000000:ℚ) (4420373610297,4425558320597), powerIntervalFromScaled (18582701122877463/31250000000000000:ℚ) (4684980853443,4690084377079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10530810004353,10533308718696), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10632655642098,10635648077457)⟩,⟨powerIntervalFromScaled (69245114942651831/100000000000000000:ℚ) (5850232819927,5854738058950), powerIntervalFromScaled (11229907382949669/15625000000000000:ℚ) (6176695850737,6180970529383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775)⟩,⟨powerIntervalFromScaled (10419122959471831/100000000000000000:ℚ) (369228316134,370981491090), powerIntervalFromScaled (133465541759159/976562500000000:ℚ) (548513158911,550804489170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11836872899452,11846032881408), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11902455523706,11911968163741)⟩,⟨powerIntervalFromScaled (144736401846108983/250000000000000000:ℚ) (4505634962613,4510795932462), powerIntervalFromScaled (301187842414732923/500000000000000000:ℚ) (4774074493295,4779145791327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10632655642098,10635648077457), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284)⟩,⟨powerIntervalFromScaled (174072472482533983/250000000000000000:ℚ) (5897601871677,5902075244641), powerIntervalFromScaled (361398705282432923/500000000000000000:ℚ) (6227952593786,6232188789878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (26313947648133983/250000000000000000:ℚ) (374744258241,376515606974), powerIntervalFromScaled (69009693318132923/500000000000000000:ℚ) (556438536829,558751464395)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11902455523706,11911968163741), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11968234332363,11978102359458)⟩,⟨powerIntervalFromScaled (586629483199264469/1000000000000000000:ℚ) (4593130536199,4598264735850), powerIntervalFromScaled (76281835486296029/125000000000000000:ℚ) (4865435589916,4870471364011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10837939728624,10841940950604)⟩,⟨powerIntervalFromScaled (700245624084664469/1000000000000000000:ℚ) (5946540076333,5950979954311), powerIntervalFromScaled (90874628572508529/125000000000000000:ℚ) (6280807692312,6285003571997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570)⟩,⟨powerIntervalFromScaled (106435257688064469/1000000000000000000:ℚ) (380885524986,382676970260), powerIntervalFromScaled (17435547823546029/125000000000000000:ℚ) (565075044268,567411322041)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11968234332363,11978102359458), powerIntervalFromScaled (55951172033/51394944000:ℚ) (12034209414720,12044435564130)⟩,⟨powerIntervalFromScaled (594464613443473263/1000000000000000000:ℚ) (4682891380439,4687995630840), powerIntervalFromScaled (154570931943948091/250000000000000000:ℚ) (4959094811836,4964091612594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10837939728624,10841940950604), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10941379016175,10945895362248)⟩,⟨powerIntervalFromScaled (704318633631673263/1000000000000000000:ℚ) (5997061826645,6001466519589), powerIntervalFromScaled (182828297037423091/250000000000000000:ℚ) (6335275678706,6339429344063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410)⟩,⟨powerIntervalFromScaled (107729919315473263/1000000000000000000:ℚ) (387662613444,389476070429), powerIntervalFromScaled (35265992646623091/250000000000000000:ℚ) (574433824774,576795191064)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (12034209414720,12044435564130), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12100380859888,12110967873131)⟩,⟨powerIntervalFromScaled (602451312469709509/1000000000000000000:ℚ) (4774948843547,4780019813423), powerIntervalFromScaled (313231554355081751/500000000000000000:ℚ) (5055083108070,5060037332214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10941379016175,10945895362248), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11045350356597,11050389019468)⟩,⟨powerIntervalFromScaled (708509197836009509/1000000000000000000:ℚ) (6049181788496,6053549543403), powerIntervalFromScaled (367873074282331751/500000000000000000:ℚ) (6391371344650,6395480831908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984)⟩,⟨powerIntervalFromScaled (109140061384409509/1000000000000000000:ℚ) (395086817710,396924192414), powerIntervalFromScaled (71379208124431751/500000000000000000:ℚ) (584526689331,586914866096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12100380859888,12110967873131), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640)⟩,⟨powerIntervalFromScaled (15264747301585627/25000000000000000:ℚ) (4869334565694,4874368768632), powerIntervalFromScaled (39674569782801817/62500000000000000:ℚ) (5153431701625,5158339589191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11045350356597,11050389019468), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948)⟩,⟨powerIntervalFromScaled (17820439838315627/25000000000000000:ℚ) (6102914899220,6107243898298), powerIntervalFromScaled (46268510428370567/62500000000000000:ℚ) (6449109739289,6453173017045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (2766649183178127/25000000000000000:ℚ) (403170210327,405033397968), powerIntervalFromScaled (9035498930389317/62500000000000000:ℚ) (595366101946,597782792981)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12233313194181,12244630184643)⟩,⟨powerIntervalFromScaled (309440330743610141/500000000000000000:ℚ) (4966080472236,4971074263789), powerIntervalFromScaled (80409254837629553/125000000000000000:ℚ) (5254172083129,5259029714678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11254890857178,11260995847812)⟩,⟨powerIntervalFromScaled (358622047585160141/500000000000000000:ℚ) (6158276365784,6162564724612), powerIntervalFromScaled (93120437228304553/125000000000000000:ℚ) (6508506167322,6512521134746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087)⟩,⟨powerIntervalFromScaled (56153959071410141/500000000000000000:ℚ) (411925622328,413816505637), powerIntervalFromScaled (18311616443029553/125000000000000000:ℚ) (606965164405,609412053490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12233313194181,12244630184643), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12300074260614,12311760376933)⟩,⟨powerIntervalFromScaled (627323927526289761/1000000000000000000:ℚ) (5065218767117,5070168341909), powerIntervalFromScaled (325953080204902067/500000000000000000:ℚ) (5357336004576,5362139298409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11254890857178,11260995847812), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11360460844230,11367109903643)⟩,⟨powerIntervalFromScaled (721788974855289761/1000000000000000000:ℚ) (6215281662886,6219527428577), powerIntervalFromScaled (374874197055052067/500000000000000000:ℚ) (6569576186980,6573540672030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776)⟩,⟨powerIntervalFromScaled (114066192441989761/1000000000000000000:ℚ) (421366622103,423287069553), powerIntervalFromScaled (74266760521402067/500000000000000000:ℚ) (619337600316,621816349318)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12300074260614,12311760376933), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12367032044472,12379090053112)⟩,⟨powerIntervalFromScaled (158979998632796873/250000000000000000:ℚ) (5166781926373,5171683315227), powerIntervalFromScaled (2064655514229281/3125000000000000:ℚ) (5462955473225,5467700182618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11360460844230,11367109903643), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11466564537961,11473764974489)⟩,⟨powerIntervalFromScaled (181613125598371873/250000000000000000:ℚ) (6273946530960,6278147680309), powerIntervalFromScaled (2358284706849281/3125000000000000:ℚ) (6632335607958,6636247365585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537)⟩,⟨powerIntervalFromScaled (28985266622171873/250000000000000000:ℚ) (431507493298,433459357262), powerIntervalFromScaled (58863284381707/390625000000000:ℚ) (632497738573,635009985507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12367032044472,12379090053112), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12434186633956,12446619307592)⟩,⟨powerIntervalFromScaled (322334582229782039/500000000000000000:ℚ) (5270802691789,5275651758855), powerIntervalFromScaled (16740628295088941/25000000000000000:ℚ) (5571062745616,5575744456061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11466564537961,11473764974489), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878)⟩,⟨powerIntervalFromScaled (365617472665482039/500000000000000000:ℚ) (6334286974073,6338441411711), powerIntervalFromScaled (18991797061366441/25000000000000000:ℚ) (6696800489245,6700657199596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (58966407120982039/500000000000000000:ℚ) (442363211951,444348326793), powerIntervalFromScaled (3824066173871441/25000000000000000:ℚ) (646460496342,649007853384)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12434186633956,12446619307592), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12501538117087,12514348234593)⟩,⟨powerIntervalFromScaled (326785868458932871/500000000000000000:ℚ) (5377314064701,5382106504602), powerIntervalFromScaled (67871254064004429/100000000000000000:ℚ) (5681690321720,5686304448179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11680374683341,11688699913831)⟩,⟨powerIntervalFromScaled (368068284497032871/500000000000000000:ℚ) (6396319257752,6400424814292), powerIntervalFromScaled (76481096921584429/100000000000000000:ℚ) (6762987136901,6766786403526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17802486909343,17849648529807)⟩,⟨powerIntervalFromScaled (60020853698232871/500000000000000000:ℚ) (453949423060,455969603161), powerIntervalFromScaled (15535169023454429/100000000000000000:ℚ) (661241361689,663825413153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12501538117087,12514348234593), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12569086581707,12582276928147)⟩,⟨powerIntervalFromScaled (82828501150092723/125000000000000000:ℚ) (5486349299920,5491080634915), powerIntervalFromScaled (687952267387109929/1000000000000000000:ℚ) (5794870939223,5799412723401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11680374683341,11688699913831), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11788081950373,11796980654870)⟩,⟨powerIntervalFromScaled (92644704566055223/125000000000000000:ℚ) (6460059906728,6464114336916), powerIntervalFromScaled (770068610761709929/1000000000000000000:ℚ) (6830912101754,6834651449806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17802486909343,17849648529807), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939)⟩,⟨powerIntervalFromScaled (15283501927692723/125000000000000000:ℚ) (466282416773,468339454484), powerIntervalFromScaled (157857388161509929/1000000000000000000:ℚ) (676856375950,679478676221)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12569086581707,12582276928147), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12636832115479,12650405482096)⟩,⟨powerIntervalFromScaled (671838276330037117/1000000000000000000:ℚ) (5597941899816,5602607476963), powerIntervalFromScaled (348672293124981033/500000000000000000:ℚ) (5910637567946,5915102075570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11788081950373,11796980654870), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11896324554870,11905804156029)⟩,⟨powerIntervalFromScaled (746298408936737117/1000000000000000000:ℚ) (6525525702604,6529526683457), powerIntervalFromScaled (387722524691681033/500000000000000000:ℚ) (6900592177051,6904269051488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939), powerIntervalFromScaled (67426411961/51394944000:ℚ) (18073532418722,18122668189401)⟩,⟨powerIntervalFromScaled (124612005599537117/1000000000000000000:ℚ) (479379104369,481474767907), powerIntervalFromScaled (80239994501781033/500000000000000000:ℚ) (693322115946,695984187378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12636832115479,12650405482096), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098)⟩,⟨powerIntervalFromScaled (340601415545984941/500000000000000000:ℚ) (5712125608517,5716720596862), powerIntervalFromScaled (706889769349806819/1000000000000000000:ℚ) (6029023404395,6033405522509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11896324554870,11905804156029), powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872)⟩,⟨powerIntervalFromScaled (375779572557284941/500000000000000000:ℚ) (6592733681445,6596678810395), powerIntervalFromScaled (780940525410706819/1000000000000000000:ℚ) (6972044396041,6975656159827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (18073532418722,18122668189401), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (63536971531434941/500000000000000000:ℚ) (493256994180,495393025464), powerIntervalFromScaled (163219739025506819/1000000000000000000:ℚ) (710655676135,713359006911)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12772914740248,12787262545621)⟩,⟨powerIntervalFromScaled (172680491018792689/250000000000000000:ℚ) (5828934406279,5833453794052), powerIntervalFromScaled (716588086758381767/1000000000000000000:ℚ) (6150061866447,6154356300724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12114417391608,12125081167496)⟩,⟨powerIntervalFromScaled (189235025471917689/250000000000000000:ℚ) (6661701131324,6665587924362), powerIntervalFromScaled (786555277245681767/1000000000000000000:ℚ) (7045286029511,7048829961817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18346796186996,18397941278065)⟩,⟨powerIntervalFromScaled (32413522707692689/250000000000000000:ℚ) (507934167629,510112280052), powerIntervalFromScaled (166076882523181767/1000000000000000000:ℚ) (728874650787,731620692744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12772914740248,12787262545621), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12841252005689,12855991241948)⟩,⟨powerIntervalFromScaled (28015838548237229/40000000000000000:ℚ) (5948402503976,5952841095799), powerIntervalFromScaled (726439806530571729/1000000000000000000:ℚ) (6273786588158,6277987860222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12114417391608,12125081167496), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12224268428071,12235535538546)⟩,⟨powerIntervalFromScaled (30497661361845229/40000000000000000:ℚ) (6732445589794,6736271479607), powerIntervalFromScaled (792289541394571729/1000000000000000000:ℚ) (7120334583277,7123807877680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18346796186996,18397941278065), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564)⟩,⟨powerIntervalFromScaled (5294108393773229/40000000000000000:ℚ) (523429255472,525651131631), powerIntervalFromScaled (169051661855771729/1000000000000000000:ℚ) (747997116255,750787282682)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12841252005689,12855991241948), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12909786689173,12924920172179)⟩,⟨powerIntervalFromScaled (355112558141479737/500000000000000000:ℚ) (6070564337721,6074916751839), powerIntervalFromScaled (14728903894757257/20000000000000000:ℚ) (6400231414719,6404333859479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12224268428071,12235535538546), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12334656410465,12346534391226)⟩,⟨powerIntervalFromScaled (384031847189129737/500000000000000000:ℚ) (6804984841307,6808747175416), powerIntervalFromScaled (15962871049993257/20000000000000000:ℚ) (7197207795626,7200607558312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18622280964443,18675470744999)⟩,⟨powerIntervalFromScaled (67585029500479737/500000000000000000:ℚ) (539761414394,542028703763), powerIntervalFromScaled (3442886349565257/20000000000000000:ℚ) (768041613420,770877276822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12909786689173,12924920172179), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12978518877483,12994049429227)⟩,⟨powerIntervalFromScaled (180052426503044983/250000000000000000:ℚ) (6195454563652,6199715229166), powerIntervalFromScaled (746604515499543459/1000000000000000000:ℚ) (6529430397523,6533428160529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12334656410465,12346534391226), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309)⟩,⟨powerIntervalFromScaled (193451708425994983/250000000000000000:ℚ) (6879336914583,6883032953485), powerIntervalFromScaled (804117543370343459/1000000000000000000:ℚ) (7275923634732,7279246882695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18622280964443,18675470744999), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (34526598797019983/250000000000000000:ℚ) (556950304039,559264620601), powerIntervalFromScaled (175355087972543459/1000000000000000000:ℚ) (789027130372,791909620208)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12978518877483,12994049429227), powerIntervalFromScaled (116129828791/102789888000:ℚ) (13047448657233,13063379105824)⟩,⟨powerIntervalFromScaled (730350015039846203/1000000000000000000:ℚ) (6323108052829,6327271206950), powerIntervalFromScaled (756918031013977237/1000000000000000000:ℚ) (6661417789374,6665304824179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12557044806531,12570167247148)⟩,⟨powerIntervalFromScaled (779671200907446203/1000000000000000000:ℚ) (6955520079947,6959146995250), powerIntervalFromScaled (810211745012677237/1000000000000000000:ℚ) (7356500296018,7359743955264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18899989485911,18955259523061)⟩,⟨powerIntervalFromScaled (141161973316146203/1000000000000000000:ℚ) (575016064572,577378984409), powerIntervalFromScaled (178684210077877237/1000000000000000000:ℚ) (810973085372,813903685771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (13047448657233,13063379105824), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13116576114860,13132909294517)⟩,⟨powerIntervalFromScaled (92580790435593053/125000000000000000:ℚ) (6453559886273,6457619571593), powerIntervalFromScaled (767386001588601923/1000000000000000000:ℚ) (6796228039813,6799998105359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12557044806531,12570167247148), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686)⟩,⟨powerIntervalFromScaled (98207130370980553/125000000000000000:ℚ) (7033552846603,7037107719168), powerIntervalFromScaled (816426386658801923/1000000000000000000:ℚ) (7438956199505,7442117103256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18899989485911,18955259523061), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863)⟩,⟨powerIntervalFromScaled (18042130793768053/125000000000000000:ℚ) (593979294824,596392353669), powerIntervalFromScaled (182131918720801923/1000000000000000000:ℚ) (833899310155,836879257612)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13116576114860,13132909294517), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13185901336633,13202640087673)⟩,⟨powerIntervalFromScaled (375549454735141503/500000000000000000:ℚ) (6586845350146,6590795411916), powerIntervalFromScaled (778008685669710947/1000000000000000000:ℚ) (6933895790579,6937542448584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12781585753406,12795983132466)⟩,⟨powerIntervalFromScaled (395882302495491503/500000000000000000:ℚ) (7113453959894,7116933777974), powerIntervalFromScaled (822761695795910947/1000000000000000000:ℚ) (7523309987131,7526384874026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863), powerIntervalFromScaled (4619292031/3426329600:ℚ) (19179924471014,19237310528964)⟩,⟨powerIntervalFromScaled (73815932670591503/500000000000000000:ℚ) (613861031106,616325721864), powerIntervalFromScaled (185698447043410947/1000000000000000000:ℚ) (857826033613,860856514657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13185901336633,13202640087673), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479)⟩,⟨powerIntervalFromScaled (38085402457769567/50000000000000000:ℚ) (6722999931050,6726834014479), powerIntervalFromScaled (78878633987087337/100000000000000000:ℚ) (7074455871176,7077972483553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12781585753406,12795983132466), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643)⟩,⟨powerIntervalFromScaled (39899706511949567/50000000000000000:ℚ) (7195242398521,7198644055899), powerIntervalFromScaled (82921789819357337/100000000000000000:ℚ) (7609580520034,7612566032341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (19179924471014,19237310528964), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (7552333972834567/50000000000000000:ℚ) (634682726712,637200496955), powerIntervalFromScaled (18938402643277337/100000000000000000:ℚ) (882773865890,885856014744)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479), powerIntervalFromScaled (117257158051/102789888000:ℚ) (13325145416829,13342703855939)⟩,⟨powerIntervalFromScaled (386237008382351791/500000000000000000:ℚ) (6862059311462,6865770859030), powerIntervalFromScaled (199929804750375149/250000000000000000:ℚ) (7217943294583,7221323020859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643), powerIntervalFromScaled (19328298229/17131648000:ℚ) (13008282403517,13023985421992)⟩,⟨powerIntervalFromScaled (402172930079701791/500000000000000000:ℚ) (7278937371728,7282257665861), powerIntervalFromScaled (208948804482825149/250000000000000000:ℚ) (7697786875835,7700679557656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (69755122591/51394944000:ℚ) (19462088624313,19521626663482)⟩,⟨powerIntervalFromScaled (77290868005201791/500000000000000000:ℚ) (656466232166,659038481597), powerIntervalFromScaled (48297221636875149/250000000000000000:ℚ) (908763782908,911898679136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (117257158051/102789888000:ℚ) (13325145416829,13342703855939), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13395064446934,13413037014880)⟩,⟨powerIntervalFromScaled (97924635577258497/125000000000000000:ℚ) (7004059365294,7007641614078), powerIntervalFromScaled (405403788046993773/500000000000000000:ℚ) (7364393253067,7367629047824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19328298229/17131648000:ℚ) (13008282403517,13023985421992), powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922)⟩,⟨powerIntervalFromScaled (101352504301733497/125000000000000000:ℚ) (7364558316475,7367793946635), powerIntervalFromScaled (421246938712593773/500000000000000000:ℚ) (7787948345895,7790744641378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69755122591/51394944000:ℚ) (19462088624313,19521626663482), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149)⟩,⟨powerIntervalFromScaled (19779660061395997/125000000000000000:ℚ) (679233776214,681861854118), powerIntervalFromScaled (98556627672793773/500000000000000000:ℚ) (935817111376,939005777510)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13395064446934,13413037014880), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13535496915098,13554306340616)⟩,⟨powerIntervalFromScaled (787404003692451873/1000000000000000000:ℚ) (7056378165616,7059911729611), powerIntervalFromScaled (210115860332870121/250000000000000000:ℚ) (7760584569743,7763410277280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364)⟩,⟨powerIntervalFromScaled (805825068517651873/1000000000000000000:ℚ) (7298472137742,7301773242046), powerIntervalFromScaled (216931469088570121/250000000000000000:ℚ) (8130507649828,8132924228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (147599208941151873/1000000000000000000:ℚ) (613662966508,616127147525), powerIntervalFromScaled (54892284502670121/250000000000000000:ℚ) (1095316882727,1098800683967)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13535496915098,13554306340616), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13676722495824,13696380285737)⟩,⟨powerIntervalFromScaled (809997825312528609/1000000000000000000:ℚ) (7353667157373,7356913636577), powerIntervalFromScaled (431886072447649151/500000000000000000:ℚ) (8076524473227,8079002287893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222)⟩,⟨powerIntervalFromScaled (819277992564028609/1000000000000000000:ℚ) (7476887929934,7480010322965), powerIntervalFromScaled (441042109856749151/500000000000000000:ℚ) (8327500435127,8329689220617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154)⟩,⟨powerIntervalFromScaled (155401270670828609/1000000000000000000:ℚ) (661549224185,664134034844), powerIntervalFromScaled (114184896986549151/500000000000000000:ℚ) (1159941830742,1163535399322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13676722495824,13696380285737), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (443853875208912769/500000000000000000:ℚ) (8405056926012,8407154186131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (448466213459212769/500000000000000000:ℚ) (8532766763082,8534711079057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (118826538327462769/500000000000000000:ℚ) (1229359677833,1233065390422)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T33Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T33Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T33Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T33Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T33Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T33Pack4Fast.wy smallRowParametersB8T33Pack4Fast.wz smallRowParametersB8T33Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T34Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9039755273129/8000000000000:ℚ),(2600547273129/8000000000000:ℚ),(-3609/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706)⟩,⟨powerIntervalFromScaled (77771797809087231/500000000000000000:ℚ) (662433220510,665020209974), powerIntervalFromScaled (968299090802801391/1000000000000000000:ℚ) (9540955594397,9541599399030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (85843723/377904000:ℚ) (389364409824,395178202431)⟩,⟨powerIntervalFromScaled (19468220491087231/500000000000000000:ℚ) (87847757450,88447040897), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341)⟩,⟨powerIntervalFromScaled (14494792962037231/500000000000000000:ℚ) (57127923653,57553191940), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706), powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178)⟩,⟨powerIntervalFromScaled (272749140257310057/500000000000000000:ℚ) (4131011529310,4136258926885), powerIntervalFromScaled (1037425994203002759/1000000000000000000:ℚ) (10549781973920,10550593925149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (389364409824,395178202431), powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057)⟩,⟨powerIntervalFromScaled (262685252888410057/500000000000000000:ℚ) (3910559869908,3915835592262), powerIntervalFromScaled (920072943775502759/1000000000000000000:ℚ) (8855782998426,8857328328913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341), powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455)⟩,⟨powerIntervalFromScaled (261564426118510057/500000000000000000:ℚ) (3886244167425,3891521939172), powerIntervalFromScaled (910017226166502759/1000000000000000000:ℚ) (8714952660140,8716674057005)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178), powerIntervalFromScaled (20502227/535364000:ℚ) (7890465095,8152129771)⟩,⟨powerIntervalFromScaled (109953151379699271/125000000000000000:ℚ) (8293658328618,8295886727514), powerIntervalFromScaled (3970921717823113/3906250000000000:ℚ) (10242066422679,10242418694813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057), powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717)⟩,⟨powerIntervalFromScaled (108644446119549271/125000000000000000:ℚ) (8150056105297,8152450382672), powerIntervalFromScaled (7781768337824351/7812500000000000:ℚ) (9942671000267,9942753083769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455), powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508)⟩,⟨powerIntervalFromScaled (106480319547161771/125000000000000000:ℚ) (7914328500359,7916987173898), powerIntervalFromScaled (7764737477143101/7812500000000000:ℚ) (9910945107417,9911072412410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (7890465095,8152129771), powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253)⟩,⟨powerIntervalFromScaled (197867201261738207/200000000000000000:ℚ) (9844823868965,9845044953374), powerIntervalFromScaled (1074345251315185881/1000000000000000000:ℚ) (11101069282033,11102736855857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717), powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249)⟩,⟨powerIntervalFromScaled (190476644321818207/200000000000000000:ℚ) (9313058874133,9314010628771), powerIntervalFromScaled (1064053208218785881/1000000000000000000:ℚ) (10946502369358,10947925984085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508), powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516)⟩,⟨powerIntervalFromScaled (182219026736478207/200000000000000000:ℚ) (8730014758872,8731717480013), powerIntervalFromScaled (1046980016143085881/1000000000000000000:ℚ) (10691599476154,10692627655277)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253), powerIntervalFromScaled (265308487/2141456000:ℚ) (103219547894,105397796806)⟩,⟨powerIntervalFromScaled (1062234213766931759/1000000000000000000:ℚ) (10919255263214,10920636197393), powerIntervalFromScaled (216390661495895327/200000000000000000:ℚ) (11215763605864,11217614212119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249), powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956)⟩,⟨powerIntervalFromScaled (1018183845251931759/1000000000000000000:ℚ) (10265965736108,10266353238289), powerIntervalFromScaled (209096438830255327/200000000000000000:ℚ) (10669326966854,10670321007028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634)⟩,⟨powerIntervalFromScaled (969521822784131759/1000000000000000000:ℚ) (9558535234668,9559154957756), powerIntervalFromScaled (200906149928995327/200000000000000000:ℚ) (10066064062345,10066159374706)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398)⟩ ![
    ⟨⟨powerIntervalFromScaled (265308487/2141456000:ℚ) (103219547894,105397796806), powerIntervalFromScaled (600080453/4282912000:ℚ) (135135676739,137817801471)⟩,⟨powerIntervalFromScaled (268215421158268289/250000000000000000:ℚ) (11078747050614,11080379199853), powerIntervalFromScaled (1082997095863430887/1000000000000000000:ℚ) (11231527916536,11233403812362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956), powerIntervalFromScaled (28562986319/102789888000:ℚ) (605394609492,613196994338)⟩,⟨powerIntervalFromScaled (256330941336593289/250000000000000000:ℚ) (10370994293615,10371537565981), powerIntervalFromScaled (1039452245345930887/1000000000000000000:ℚ) (10579809513705,10580667019774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634), powerIntervalFromScaled (948559667/2569747200:ℚ) (1127487183428,1138780105105)⟩,⟨powerIntervalFromScaled (243191363567418289/250000000000000000:ℚ) (9605219315555,9605774863452), powerIntervalFromScaled (991136722781530887/1000000000000000000:ℚ) (9870973243330,9871157316096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/4282912000:ℚ) (135135676739,137817801471), powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028)⟩,⟨powerIntervalFromScaled (537634030210602969/500000000000000000:ℚ) (11114961274236,11116650926799), powerIntervalFromScaled (1085331965539629659/1000000000000000000:ℚ) (11266816513806,11268749136084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28562986319/102789888000:ℚ) (605394609492,613196994338), powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219)⟩,⟨powerIntervalFromScaled (512146116001052969/500000000000000000:ℚ) (10355799688191,10356320329961), powerIntervalFromScaled (1038306072264329659/1000000000000000000:ℚ) (10562820791701,10563652509048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1127487183428,1138780105105), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140)⟩,⟨powerIntervalFromScaled (483848716205002969/500000000000000000:ℚ) (9532309080333,9532964712395), powerIntervalFromScaled (986096814870729659/1000000000000000000:ℚ) (9797840415908,9798127749966)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028), powerIntervalFromScaled (739007411/4282912000:ℚ) (213222051278,217001642315)⟩,⟨powerIntervalFromScaled (107665845536585459/100000000000000000:ℚ) (11135902597473,11137625579628), powerIntervalFromScaled (135834129077124029/125000000000000000:ℚ) (11287100727137,11289066028389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219), powerIntervalFromScaled (10509804563/34263296000:ℚ) (751651362978,760586818110)⟩,⟨powerIntervalFromScaled (102229993778635459/100000000000000000:ℚ) (10326472742519,10326949796046), powerIntervalFromScaled (129526562998836529/125000000000000000:ℚ) (10531811762650,10532596510086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140), powerIntervalFromScaled (5159579209/12848736000:ℚ) (1355879183781,1368306703008)⟩,⟨powerIntervalFromScaled (96152794929655459/100000000000000000:ℚ) (9443789023033,9444565091509), powerIntervalFromScaled (122495959242711529/125000000000000000:ℚ) (9709132826800,9709544362141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (739007411/4282912000:ℚ) (213222051278,217001642315), powerIntervalFromScaled (80847089/428291200:ℚ) (259583011791,263947172864)⟩,⟨powerIntervalFromScaled (269257945793280467/250000000000000000:ℚ) (11141527548604,11143259492934), powerIntervalFromScaled (1087018925784575853/1000000000000000000:ℚ) (11292334364426,11294308105879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10509804563/34263296000:ℚ) (751651362978,760586818110), powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424)⟩,⟨powerIntervalFromScaled (254837688129280467/250000000000000000:ℚ) (10283108076675,10283520897788), powerIntervalFromScaled (1033175994614575853/1000000000000000000:ℚ) (10486887118836,10487604051478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5159579209/12848736000:ℚ) (1355879183781,1368306703008), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1478698811109,1491661316496)⟩,⟨powerIntervalFromScaled (238565092202480467/250000000000000000:ℚ) (9339847213007,9340763180391), powerIntervalFromScaled (972753212534275853/1000000000000000000:ℚ) (9605042991524,9605598782421)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (259583011791,263947172864), powerIntervalFromScaled (877934369/4282912000:ℚ) (310937534451,315904579401)⟩,⟨powerIntervalFromScaled (1076388145922792109/1000000000000000000:ℚ) (11131830385670,11133546882167), powerIntervalFromScaled (27159243424572977/25000000000000000:ℚ) (11282512250112,11284470154479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424), powerIntervalFromScaled (34495841059/102789888000:ℚ) (915245908706,925293758638)⟩,⟨powerIntervalFromScaled (1015449227999092109/1000000000000000000:ℚ) (10225828246257,10226156627456), powerIntervalFromScaled (25730045433910477/25000000000000000:ℚ) (10428180880655,10428809612788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1478698811109,1491661316496), powerIntervalFromScaled (5576360083/12848736000:ℚ) (1607326054150,1620798702968)⟩,⟨powerIntervalFromScaled (945898733566092109/1000000000000000000:ℚ) (9220706649834,9221780931162), powerIntervalFromScaled (24111453926277977/25000000000000000:ℚ) (9485799410156,9486518468847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (877934369/4282912000:ℚ) (310937534451,315904579401), powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328)⟩,⟨powerIntervalFromScaled (1074728829054209567/1000000000000000000:ℚ) (11106843009832,11108519756883), powerIntervalFromScaled (1084727013490274121/1000000000000000000:ℚ) (11257670099463,11259588003568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34495841059/102789888000:ℚ) (915245908706,925293758638), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243)⟩,⟨powerIntervalFromScaled (1010600680062709567/1000000000000000000:ℚ) (10154784732252,10155009025829), powerIntervalFromScaled (1024296176064774121/1000000000000000000:ℚ) (10355857771388,10356378499606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5576360083/12848736000:ℚ) (1607326054150,1620798702968), powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758)⟩,⟨powerIntervalFromScaled (936447848711209567/1000000000000000000:ℚ) (9086626502822,9087876308169), powerIntervalFromScaled (955088161520374121/1000000000000000000:ℚ) (9351668138878,9352568279318)⟩⟩]))

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328), powerIntervalFromScaled (543162403/2141456000:ℚ) (495727480687,502574893462)⟩,⟨powerIntervalFromScaled (16645529371430901/15625000000000000:ℚ) (10965398722039,10966851993861), powerIntervalFromScaled (21692644850925939/20000000000000000:ℚ) (11256237445935,11258153045621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243), powerIntervalFromScaled (19472741057/51394944000:ℚ) (1193794722254,1205437194158)⟩,⟨powerIntervalFromScaled (15547307026593401/15625000000000000:ℚ) (9927550344489,9927653998822), powerIntervalFromScaled (20420095593315939/20000000000000000:ℚ) (10307421760640,10307870563194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758), powerIntervalFromScaled (3100765697/6424368000:ℚ) (2028469136157,2043299453034)⟩,⟨powerIntervalFromScaled (14238147247099651/15625000000000000:ℚ) (8732059568597,8733759751473), powerIntervalFromScaled (18943767676803939/20000000000000000:ℚ) (9239050812632,9240100861313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (495727480687,502574893462), powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428)⟩,⟨powerIntervalFromScaled (1055883180015326221/1000000000000000000:ℚ) (10824288893382,10825521836867), powerIntervalFromScaled (1075516092528412827/1000000000000000000:ℚ) (11118696084551,11120391677167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19472741057/51394944000:ℚ) (1193794722254,1205437194158), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1401998825133,1414632981219)⟩,⟨powerIntervalFromScaled (979753977536226221/1000000000000000000:ℚ) (9706044559994,9706460398407), powerIntervalFromScaled (1005709368371712827/1000000000000000000:ℚ) (10083272151891,10083392393481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3100765697/6424368000:ℚ) (2028469136157,2043299453034), powerIntervalFromScaled (1654578067/3212184000:ℚ) (2339010644594,2354579343950)⟩,⟨powerIntervalFromScaled (885759341263126221/1000000000000000000:ℚ) (8378159998996,8380289117248), powerIntervalFromScaled (922241926981412827/1000000000000000000:ℚ) (8886252558025,8887759371016)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (531584228423362769/500000000000000000:ℚ) (10933246830812,10934649669516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1401998825133,1414632981219), powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616)⟩,⟨powerIntervalFromScaled (936222151790645347/1000000000000000000:ℚ) (9083432087856,9084686040566), powerIntervalFromScaled (493745058743462769/500000000000000000:ℚ) (9818041169345,9818300058558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/3212184000:ℚ) (2339010644594,2354579343950), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (820069590730745347/1000000000000000000:ℚ) (7487428429732,7490540072303), powerIntervalFromScaled (446894467770412769/500000000000000000:ℚ) (8489179099822,8491175926216)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065)⟩,⟨powerIntervalFromScaled (1573428288187/2000000000000:ℚ) (7047361867248,7050903861081), powerIntervalFromScaled (1081657871770168241/1000000000000000000:ℚ) (11211302908014,11213146364077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949)⟩,⟨powerIntervalFromScaled (6733891476051/10000000000000:ℚ) (5616801817924,5621455964423), powerIntervalFromScaled (995250692070768241/1000000000000000000:ℚ) (9930796634166,9930895660188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731)⟩,⟨powerIntervalFromScaled (4448316196269/10000000000000:ℚ) (3067732647566,3072942222495), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (443772304720014119/1000000000000000000:ℚ) (3057081897479,3062288678431), powerIntervalFromScaled (129655840869438229/125000000000000000:ℚ) (10547126654678,10547934583436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651)⟩,⟨powerIntervalFromScaled (333751671196814119/1000000000000000000:ℚ) (2017485175682,2022127733434), powerIntervalFromScaled (115485529722538229/125000000000000000:ℚ) (8909345382433,8910822903247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86859913941375729/125000000000000000:ℚ) (5880181745184,5884666900700)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831)⟩,⟨powerIntervalFromScaled (69308770084497241/1000000000000000000:ℚ) (203722809332,204864982984), powerIntervalFromScaled (496477164982189943/500000000000000000:ℚ) (9897390008391,9897536590194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441273444786439943/500000000000000000:ℚ) (8333872771384,8336054075732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581221784919002759/1000000000000000000:ℚ) (4531498395366,4536651703840)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831), powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191)⟩,⟨powerIntervalFromScaled (71701300819398609/1000000000000000000:ℚ) (214061929672,215246768311), powerIntervalFromScaled (666645170424306819/1000000000000000000:ℚ) (5534934763511,5539637865203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381)⟩,⟨powerIntervalFromScaled (30183673000398609/1000000000000000000:ℚ) (60592634234,61038533462), powerIntervalFromScaled (593519143594206819/1000000000000000000:ℚ) (4672030928719,4677138935056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (660310591773201391/1000000000000000000:ℚ) (5458382689245,5463129996149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (301310390341712769/500000000000000000:ℚ) (4776908291192,4781978524825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280695107010412769/500000000000000000:ℚ) (4307732318103,4312944765093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (61863545586987231/500000000000000000:ℚ) (474421381231,476502484428), powerIntervalFromScaled (224746639492707311/250000000000000000:ℚ) (8561287247062,8563197031238)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T34Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T34Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286671351404562769/500000000000000000:ℚ) (4442169808963,4447348673075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089), powerIntervalFromScaled (1753110803/2141456000:ℚ) (6451927237870,6464850092106)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152936542365897333/1000000000000000000:ℚ) (646299570019,648846524895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061), powerIntervalFromScaled (19124323/30232320:ℚ) (3668098264851,3684934864008)⟩,⟨powerIntervalFromScaled (78441031040860057/500000000000000000:ℚ) (670764717935,673372159111), powerIntervalFromScaled (427875160719397333/1000000000000000000:ℚ) (2898654594299,2903813418749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553)⟩,⟨powerIntervalFromScaled (50079550863610057/500000000000000000:ℚ) (348571224004,350255268864), powerIntervalFromScaled (394500988765997333/1000000000000000000:ℚ) (2574832946472,2579854255190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1753110803/2141456000:ℚ) (6451927237870,6464850092106), powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (235362399745402759/1000000000000000000:ℚ) (1212112932860,1215791322536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3668098264851,3684934864008), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (138254376485608537/500000000000000000:ℚ) (1533246709051,1537380729936), powerIntervalFromScaled (513745297047302759/1000000000000000000:ℚ) (3784978274580,3790262216328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553), powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765)⟩,⟨powerIntervalFromScaled (95941537977458537/500000000000000000:ℚ) (899817449943,902934311579), powerIntervalFromScaled (457003422311102759/1000000000000000000:ℚ) (3190944136479,3196182218404)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7642274495081,7651663499193)⟩,⟨powerIntervalFromScaled (14208726826099271/125000000000000000:ℚ) (419232414429,421146205588), powerIntervalFromScaled (109942702756565701/500000000000000000:ℚ) (1097619051166,1101106855050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425)⟩,⟨powerIntervalFromScaled (48802321573199271/125000000000000000:ℚ) (2536057668491,2541058724639), powerIntervalFromScaled (249227295661615701/500000000000000000:ℚ) (3621777344980,3627062996913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467)⟩,⟨powerIntervalFromScaled (36261431710174271/125000000000000000:ℚ) (1644338882029,1648606835286), powerIntervalFromScaled (206859976328215701/500000000000000000:ℚ) (2759838980669,2764945580201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7642274495081,7651663499193), powerIntervalFromScaled (7670051947/8565824000:ℚ) (7851341308128,7860018451216)⟩,⟨powerIntervalFromScaled (31136864337607449/200000000000000000:ℚ) (663307650917,665896793937), powerIntervalFromScaled (12914126431904901/62500000000000000:ℚ) (1002419954037,1005736266469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5086166943601,5101892377512)⟩,⟨powerIntervalFromScaled (86299385811687449/200000000000000000:ℚ) (2934514713721,2939685458483), powerIntervalFromScaled (30252419676242401/62500000000000000:ℚ) (3470001687064,3475279459530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110)⟩,⟨powerIntervalFromScaled (64575221759727449/200000000000000000:ℚ) (1922308231187,1926865473488), powerIntervalFromScaled (23971108457561151/62500000000000000:ℚ) (2471123118392,2476088344580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7670051947/8565824000:ℚ) (7851341308128,7860018451216), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913)⟩,⟨powerIntervalFromScaled (40573416438246751/250000000000000000:ℚ) (704781642632,707471060274), powerIntervalFromScaled (3295890386439327/15625000000000000:ℚ) (1033073096763,1036445990806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5086166943601,5101892377512), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890)⟩,⟨powerIntervalFromScaled (109239651113821751/250000000000000000:ℚ) (2988853659624,2994041270194), powerIntervalFromScaled (15232950662025529/31250000000000000:ℚ) (3505778544506,3511059017926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110), powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301)⟩,⟨powerIntervalFromScaled (79936693703546751/250000000000000000:ℚ) (1895191241846,1899722951340), powerIntervalFromScaled (11831936066200529/31250000000000000:ℚ) (2425058453249,2429996778851)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913), powerIntervalFromScaled (15621936209/17131648000:ℚ) (8170699182427,8178240246238)⟩,⟨powerIntervalFromScaled (35389956522038207/200000000000000000:ℚ) (799515914693,802421506457), powerIntervalFromScaled (50359152337955681/250000000000000000:ℚ) (965908160068,969155313142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890), powerIntervalFromScaled (1524146347/2015488000:ℚ) (5422951640050,5438126014785)⟩,⟨powerIntervalFromScaled (90192241151098207/200000000000000000:ℚ) (3129589904060,3134814661638), powerIntervalFromScaled (119211442444880681/250000000000000000:ℚ) (3395039852321,3400310241322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164)⟩,⟨powerIntervalFromScaled (65868385243518207/200000000000000000:ℚ) (1978719286867,1983327891972), powerIntervalFromScaled (89845203534305681/250000000000000000:ℚ) (2247403142011,2252225725411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (15621936209/17131648000:ℚ) (8170699182427,8178240246238), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8278690731581,8285834665332)⟩,⟨powerIntervalFromScaled (177967509967219711/1000000000000000000:ℚ) (806232539439,809152820647), powerIntervalFromScaled (201837025225557037/1000000000000000000:ℚ) (968710218782,971962748823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1524146347/2015488000:ℚ) (5422951640050,5438126014785), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922)⟩,⟨powerIntervalFromScaled (451272106508219711/1000000000000000000:ℚ) (3132737719832,3137963202781), powerIntervalFromScaled (476611779463257037/1000000000000000000:ℚ) (3392609962579,3397880072753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164), powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723)⟩,⟨powerIntervalFromScaled (325170508228119711/1000000000000000000:ℚ) (1942266971189,1946842654544), powerIntervalFromScaled (354717218394157037/1000000000000000000:ℚ) (2204988086293,2209780109796)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8278690731581,8285834665332), powerIntervalFromScaled (15809824419/17131648000:ℚ) (8387453209369,8394190700699)⟩,⟨powerIntervalFromScaled (178320019409533409/1000000000000000000:ℚ) (808563088041,811488447371), powerIntervalFromScaled (201574708716451489/1000000000000000000:ℚ) (966874273265,970123281566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5654006734797,5668747521467)⟩,⟨powerIntervalFromScaled (450864337332733409/1000000000000000000:ℚ) (3128609331567,3133833862258), powerIntervalFromScaled (475661342021251489/1000000000000000000:ℚ) (3382745701186,3388014653759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461)⟩,⟨powerIntervalFromScaled (320205374733333409/1000000000000000000:ℚ) (1899157621420,1903693100206), powerIntervalFromScaled (349261346366251489/1000000000000000000:ℚ) (2155691175655,2160446206081)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (41/128:ℚ) (826431405671,835893741927)⟩ ![
    ⟨⟨powerIntervalFromScaled (15809824419/17131648000:ℚ) (8387453209369,8394190700699), powerIntervalFromScaled (31713592943/34263296000:ℚ) (8442123819628,8448654580105)⟩,⟨powerIntervalFromScaled (183477383844776779/1000000000000000000:ℚ) (842900602465,845899675193), powerIntervalFromScaled (195748835876987001/1000000000000000000:ℚ) (926382961318,929553006051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5654006734797,5668747521467), powerIntervalFromScaled (159200799599/205579776000:ℚ) (5712589733159,5727213675877)⟩,⟨powerIntervalFromScaled (455621474267576779/1000000000000000000:ℚ) (3176878460428,3182113638579), powerIntervalFromScaled (469093483334187001/1000000000000000000:ℚ) (3314827699617,3320087553960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461), powerIntervalFromScaled (43800238289/51394944000:ℚ) (7045597131647,7056872091759)⟩,⟨powerIntervalFromScaled (322655632679376779/1000000000000000000:ℚ) (1920393749283,1924949207076), powerIntervalFromScaled (338112035061087001/1000000000000000000:ℚ) (2056048692380,2060723963288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (826431405671,835893741927), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (31713592943/34263296000:ℚ) (8442123819628,8448654580105), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824)⟩,⟨powerIntervalFromScaled (183096181634234137/1000000000000000000:ℚ) (840347238162,843340899811), powerIntervalFromScaled (195187666843716351/1000000000000000000:ℚ) (922511544824,925673908121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159200799599/205579776000:ℚ) (5712589733159,5727213675877), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227)⟩,⟨powerIntervalFromScaled (454826629293934137/1000000000000000000:ℚ) (3168797264921,3174030734328), powerIntervalFromScaled (468141075490616351/1000000000000000000:ℚ) (3305014903158,3310273278715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43800238289/51394944000:ℚ) (7045597131647,7056872091759), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585)⟩,⟨powerIntervalFromScaled (319535081858134137/1000000000000000000:ℚ) (1893361212974,1897891179351), powerIntervalFromScaled (334840335641816351/1000000000000000000:ℚ) (2027091918639,2031742724022)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (39/128:ℚ) (740698825247,749554316474)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824), powerIntervalFromScaled (31901481153/34263296000:ℚ) (8552044326827,8558154571421)⟩,⟨powerIntervalFromScaled (91275825348420491/500000000000000000:ℚ) (836704095513,839690017292), powerIntervalFromScaled (194463385248721057/1000000000000000000:ℚ) (917522384160,920674813772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227), powerIntervalFromScaled (160695948481/205579776000:ℚ) (5830740857600,5845120847578)⟩,⟨powerIntervalFromScaled (226927511540570491/500000000000000000:ℚ) (3158927732902,3164159075271), powerIntervalFromScaled (467012033177621057/1000000000000000000:ℚ) (3293394074044,3298650644220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585), powerIntervalFromScaled (2951065361/3426329600:ℚ) (7210706552875,7221481864942)⟩,⟨powerIntervalFromScaled (158109460672370491/500000000000000000:ℚ) (1864766603413,1869269001427), powerIntervalFromScaled (331372927271921057/1000000000000000000:ℚ) (1996544350888,2001168702143)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (740698825247,749554316474), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (31901481153/34263296000:ℚ) (8552044326827,8558154571421), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8607294440567,8613190886216)⟩,⟨powerIntervalFromScaled (90922210331971747/500000000000000000:ℚ) (831979864659,834955715787), powerIntervalFromScaled (38715334080489509/200000000000000000:ℚ) (911425911596,914566149794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160695948481/205579776000:ℚ) (5830740857600,5845120847578), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5890309567247,5904562411944)⟩,⟨powerIntervalFromScaled (226353634045571747/500000000000000000:ℚ) (3147281371278,3152510146697), powerIntervalFromScaled (93141403465029509/200000000000000000:ℚ) (3279978061172,3285232473821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2951065361/3426329600:ℚ) (7210706552875,7221481864942), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710)⟩,⟨powerIntervalFromScaled (156353871057271747/500000000000000000:ℚ) (1834639970669,1839112641286), powerIntervalFromScaled (65542089559529509/200000000000000000:ℚ) (1964437091638,1969032913826)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (37/128:ℚ) (660042563228,668285479122)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8607294440567,8613190886216), powerIntervalFromScaled (32089369363/34263296000:ℚ) (8662737938505,8668418215285)⟩,⟨powerIntervalFromScaled (11310945902877709/62500000000000000:ℚ) (826184651510,829148096228), powerIntervalFromScaled (48132054032660417/250000000000000000:ℚ) (904233937612,907359718203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5890309567247,5904562411944), powerIntervalFromScaled (54063699121/68526592000:ℚ) (5950207429058,5964329658299)⟩,⟨powerIntervalFromScaled (28211499384040209/62500000000000000:ℚ) (3133870765566,3139096508497), powerIntervalFromScaled (116056675865660417/250000000000000000:ℚ) (3264780787944,3270032661392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710), powerIntervalFromScaled (44731722541/51394944000:ℚ) (7377896241435,7388148073670)⟩,⟨powerIntervalFromScaled (19312634287971459/62500000000000000:ℚ) (1803013108603,1807453806163), powerIntervalFromScaled (80963387444335417/250000000000000000:ℚ) (1930802960807,1935368088114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (660042563228,668285479122), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (32089369363/34263296000:ℚ) (8662737938505,8668418215285), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458)⟩,⟨powerIntervalFromScaled (89972224429545591/500000000000000000:ℚ) (819329977619,822278672285), powerIntervalFromScaled (191318731471627123/1000000000000000000:ℚ) (895959652357,899068697779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54063699121/68526592000:ℚ) (5950207429058,5964329658299), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586)⟩,⟨powerIntervalFromScaled (224942914523145591/500000000000000000:ℚ) (3118709580669,3123931795978), powerIntervalFromScaled (462571782416327123/1000000000000000000:ℚ) (3247817253554,3253066172674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44731722541/51394944000:ℚ) (7377896241435,7388148073670), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523)⟩,⟨powerIntervalFromScaled (152551379676295591/500000000000000000:ℚ) (1769919593298,1774325981071), powerIntervalFromScaled (319802901178627123/1000000000000000000:ℚ) (1895676532459,1900208703769)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (35/128:ℚ) (584412078957,592039390502)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458), powerIntervalFromScaled (32277257573/34263296000:ℚ) (8774205517738,8779446319327)⟩,⟨powerIntervalFromScaled (11172064705951627/62500000000000000:ℚ) (811428783081,814360373336), powerIntervalFromScaled (189948941428598067/1000000000000000000:ℚ) (886617629884,889707648384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586), powerIntervalFromScaled (32737249249/41115955200:ℚ) (6070991764293,6084842279727)⟩,⟨powerIntervalFromScaled (28013339953451627/62500000000000000:ℚ) (3101812562704,3107030721751), powerIntervalFromScaled (460742961059898067/1000000000000000000:ℚ) (3229103535336,3234349047674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523), powerIntervalFromScaled (45197464667/51394944000:ℚ) (7547170338389,7556874595910)⟩,⟨powerIntervalFromScaled (18813137977307877/62500000000000000:ℚ) (1735394825787,1739764471632), powerIntervalFromScaled (315559186126798067/1000000000000000000:ℚ) (1859094175572,1863591030133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (584412078957,592039390502), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (32277257573/34263296000:ℚ) (8774205517738,8779446319327), powerIntervalFromScaled (952094167/1007744000:ℚ) (8830229813781,8835247295240)⟩,⟨powerIntervalFromScaled (88700790224239981/500000000000000000:ℚ) (802495432530,805407550563), powerIntervalFromScaled (188419587779628227/1000000000000000000:ℚ) (876223835214,879292518128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32737249249/41115955200:ℚ) (6070991764293,6084842279727), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6131878812593,6145588193628)⟩,⟨powerIntervalFromScaled (223183745304839981/500000000000000000:ℚ) (3083195541943,3088409078726), powerIntervalFromScaled (458740963124128227/1000000000000000000:ℚ) (3208656792193,3213898404164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45197464667/51394944000:ℚ) (7547170338389,7556874595910), powerIntervalFromScaled (267237269/302323200:ℚ) (7632590324568,7642011677428)⟩,⟨powerIntervalFromScaled (148362571114839981/500000000000000000:ℚ) (1699476079501,1703806451640), powerIntervalFromScaled (311123105714528227/1000000000000000000:ℚ) (1821094099203,1825553172411)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (33/128:ℚ) (513754566123,520766039602)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8830229813781,8835247295240), powerIntervalFromScaled (32465145783/34263296000:ℚ) (8886447923518,8891239687309)⟩,⟨powerIntervalFromScaled (87945393547508089/500000000000000000:ℚ) (792545724319,795435986220), powerIntervalFromScaled (186731429954775413/1000000000000000000:ℚ) (864795634347,867840653476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6131878812593,6145588193628), powerIntervalFromScaled (165181395127/205579776000:ℚ) (6193096162828,6206660867192)⟩,⟨powerIntervalFromScaled (222174334553358089/500000000000000000:ℚ) (3062875436864,3068083744215), powerIntervalFromScaled (456566530073575413/1000000000000000000:ℚ) (3186495269185,3191732442315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7632590324568,7642011677428), powerIntervalFromScaled (15221068931/17131648000:ℚ) (7718532950020,7727665276656)⟩,⟨powerIntervalFromScaled (146124114080158089/500000000000000000:ℚ) (1662202552843,1666491015756), powerIntervalFromScaled (306495378876075413/1000000000000000000:ℚ) (1781716402447,1786135121756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (513754566123,520766039602), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (32465145783/34263296000:ℚ) (8886447923518,8891239687309), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406)⟩,⟨powerIntervalFromScaled (87110687469761031/500000000000000000:ℚ) (781596903009,784462906235), powerIntervalFromScaled (184885245986285881/1000000000000000000:ℚ) (852351807340,855370812442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165181395127/205579776000:ℚ) (6193096162828,6206660867192), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (221078838873811031/500000000000000000:ℚ) (3040870259383,3046072685225), powerIntervalFromScaled (454220422055285881/1000000000000000000:ℚ) (3162638303257,3167870450499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15221068931/17131648000:ℚ) (7718532950020,7727665276656), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167)⟩,⟨powerIntervalFromScaled (143790073781711031/500000000000000000:ℚ) (1623615427458,1627859237918), powerIntervalFromScaled (301676743336085881/1000000000000000000:ℚ) (1741003129687,1745378810650)⟩⟩]))

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (31/128:ℚ) (448014712291,454413011933)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406), powerIntervalFromScaled (32653033993/34263296000:ℚ) (8999466010797,9003799119167)⟩,⟨powerIntervalFromScaled (172394081530831759/1000000000000000000:ℚ) (769667675341,772506996294), powerIntervalFromScaled (182881833540456221/1000000000000000000:ℚ) (838912564615,841903181013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (55558848003/68526592000:ℚ) (6316522907238,6329787559944)⟩,⟨powerIntervalFromScaled (439795237453131759/1000000000000000000:ℚ) (3017199121286,3022394964949), powerIntervalFromScaled (451703418930356221/1000000000000000000:ℚ) (3137106330229,3142332812337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167), powerIntervalFromScaled (46128948919/51394944000:ℚ) (7891988148477,7900523928550)⟩,⟨powerIntervalFromScaled (282721600592531759/1000000000000000000:ℚ) (1583757932757,1587954236018), powerIntervalFromScaled (296667956639456221/1000000000000000000:ℚ) (1698998331646,1703328174110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (448014712291,454413011933), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (32653033993/34263296000:ℚ) (8999466010797,9003799119167), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9056266201076,9060366357992)⟩,⟨powerIntervalFromScaled (170409663258127523/1000000000000000000:ℚ) (756778229880,759588421613), powerIntervalFromScaled (1411890711264477/7812500000000000:ℚ) (824499566688,827459393013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55558848003/68526592000:ℚ) (6316522907238,6329787559944), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6378732867883,6391842109984)⟩,⟨powerIntervalFromScaled (437262088058927523/1000000000000000000:ℚ) (2991882241942,2997070750539), powerIntervalFromScaled (14031760043679783/31250000000000000:ℚ) (3109920893078,3115141015047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46128948919/51394944000:ℚ) (7891988148477,7900523928550), powerIntervalFromScaled (7726969997/8565824000:ℚ) (7979501731134,7987729926429)⟩,⟨powerIntervalFromScaled (277673306414427523/1000000000000000000:ℚ) (1542675417420,1546821243562), powerIntervalFromScaled (2277107791201977/7812500000000000:ℚ) (1655748132912,1660029217369)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9056266201076,9060366357992), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266)⟩,⟨powerIntervalFromScaled (81286899906895133/500000000000000000:ℚ) (706556900326,709250530216), powerIntervalFromScaled (36327192760575327/200000000000000000:ℚ) (830588998212,833561877082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6378732867883,6391842109984), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217)⟩,⟨powerIntervalFromScaled (214143971909345133/500000000000000000:ℚ) (2902734667871,2907894880564), powerIntervalFromScaled (89877859424435327/200000000000000000:ℚ) (3113689849594,3118910873638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (7979501731134,7987729926429), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8156103371984,8163697614441)⟩,⟨powerIntervalFromScaled (131805838048145133/500000000000000000:ℚ) (1430052867418,1434052119872), powerIntervalFromScaled (57862482159415327/200000000000000000:ℚ) (1637901331203,1642161825147)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9285410410203,9288554443770)⟩,⟨powerIntervalFromScaled (39447005100793289/250000000000000000:ℚ) (676422549406,679043794083), powerIntervalFromScaled (176274110162630887/1000000000000000000:ℚ) (795066497426,797962313523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217), powerIntervalFromScaled (85207208107/102789888000:ℚ) (6630889861114,6643341149203)⟩,⟨powerIntervalFromScaled (105577337464968289/250000000000000000:ℚ) (2843817081836,2848956442601), powerIntervalFromScaled (442904313200130887/1000000000000000000:ℚ) (3048363472282,3053567926497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8156103371984,8163697614441), powerIntervalFromScaled (23646652117/25697472000:ℚ) (8334807634777,8341742667537)⟩,⟨powerIntervalFromScaled (63117299506618289/250000000000000000:ℚ) (1342740444555,1346617331834), powerIntervalFromScaled (277708713454430887/1000000000000000000:ℚ) (1542962372142,1547108556266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9285410410203,9288554443770), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353)⟩,⟨powerIntervalFromScaled (76193338294352969/500000000000000000:ℚ) (642912755569,645451233141), powerIntervalFromScaled (170304492193229659/1000000000000000000:ℚ) (756097021749,758905665257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85207208107/102789888000:ℚ) (6630889861114,6643341149203), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932)⟩,⟨powerIntervalFromScaled (207830263965402969/500000000000000000:ℚ) (2778742600432,2783856890801), powerIntervalFromScaled (435756547102129659/1000000000000000000:ℚ) (2976867337948,2982051351077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23646652117/25697472000:ℚ) (8334807634777,8341742667537), powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719)⟩,⟨powerIntervalFromScaled (120289966026052969/500000000000000000:ℚ) (1251507433830,1255247723996), powerIntervalFromScaled (265364769735829659/1000000000000000000:ℚ) (1443946772328,1447964777157)⟩⟩])

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485)⟩,⟨powerIntervalFromScaled (11110932984885459/100000000000000000:ℚ) (405528529321,407399203651), powerIntervalFromScaled (175705761123874121/1000000000000000000:ℚ) (791329875047,794217453860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829)⟩,⟨powerIntervalFromScaled (36884407591445459/100000000000000000:ℚ) (2334247245558,2339128834240), powerIntervalFromScaled (439924511633374121/1000000000000000000:ℚ) (3018492915326,3023689125623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587)⟩,⟨powerIntervalFromScaled (17203291783865459/100000000000000000:ℚ) (767316706910,770150738161), powerIntervalFromScaled (264258919233174121/1000000000000000000:ℚ) (1435177584832,1439183776526)⟩⟩]

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (70249411775862769/500000000000000000:ℚ) (571079875860,573432276491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (199615033252412769/500000000000000000:ℚ) (2619980882288,2625024715840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (100844714915712769/500000000000000000:ℚ) (967677068211,970927617063)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1684389038801/10000000000000:ℚ) (744045464712,746826571107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009)⟩,⟨powerIntervalFromScaled (38790897260620491/500000000000000000:ℚ) (240145987780,241435337188), powerIntervalFromScaled (170228576738985881/1000000000000000000:ℚ) (755605426319,758412951998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943)⟩,⟨powerIntervalFromScaled (24629931467614119/1000000000000000000:ℚ) (45040405056,45391184451), powerIntervalFromScaled (64037362312029509/500000000000000000:ℚ) (498933869136,501086250244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298)⟩,⟨powerIntervalFromScaled (112718317574420491/500000000000000000:ℚ) (1138273796447,1141831153103), powerIntervalFromScaled (361753344467885881/1000000000000000000:ℚ) (2269078426528,2273916181404)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062)⟩,⟨powerIntervalFromScaled (112576603362133409/1000000000000000000:ℚ) (413363960373,415259367735), powerIntervalFromScaled (164555778712716351/1000000000000000000:ℚ) (719157065820,721880409233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11910295311063,11919850219760)⟩,⟨powerIntervalFromScaled (23994929217483649/1000000000000000000:ℚ) (43356579388,43696635573), powerIntervalFromScaled (81192212040666591/1000000000000000000:ℚ) (256620655119,257973877580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15909072947192,15942992789396)⟩,⟨powerIntervalFromScaled (302905571174433409/1000000000000000000:ℚ) (1751357522601,1755744277796), powerIntervalFromScaled (378319327746116351/1000000000000000000:ℚ) (2422231528928,2427168162976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500)⟩,⟨powerIntervalFromScaled (23579646229038207/200000000000000000:ℚ) (442173999533,444158538134), powerIntervalFromScaled (172842225218257037/1000000000000000000:ℚ) (772587975841,775433853111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11910295311063,11919850219760), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807)⟩,⟨powerIntervalFromScaled (9163188151042963/1000000000000000000:ℚ) (10646469073,10751629182), powerIntervalFromScaled (13915332331941793/200000000000000000:ℚ) (204872459522,206019413973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15909072947192,15942992789396), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451)⟩,⟨powerIntervalFromScaled (66060220390638207/200000000000000000:ℚ) (1987131220308,1991747284904), powerIntervalFromScaled (409413599413357037/1000000000000000000:ℚ) (2718035009241,2723123938731)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563)⟩,⟨powerIntervalFromScaled (67066054112645613/500000000000000000:ℚ) (533726069468,535976661008), powerIntervalFromScaled (5141163718788029/31250000000000000:ℚ) (718911387763,721634154877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12439365180173,12451826815250)⟩,⟨powerIntervalFromScaled (55180480195637/3906250000000000:ℚ) (20017657658,20197062026), powerIntervalFromScaled (23407206768004387/500000000000000000:ℚ) (114937558226,115676989769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16680954944989,16720153928528)⟩,⟨powerIntervalFromScaled (184584581866745613/500000000000000000:ℚ) (2337248916874,2342132460991), powerIntervalFromScaled (6448539193714327/15625000000000000:ℚ) (2749982914877,2755085430832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872)⟩,⟨powerIntervalFromScaled (33896254362121751/250000000000000000:ℚ) (542180226206,544454180300), powerIntervalFromScaled (166800131168456399/1000000000000000000:ℚ) (733509495072,736266297367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12439365180173,12451826815250), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665)⟩,⟨powerIntervalFromScaled (8421650552243601/1000000000000000000:ℚ) (9413357746,9508018323), powerIntervalFromScaled (10502288509603249/250000000000000000:ℚ) (98140966052,98794748756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16680954944989,16720153928528), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950)⟩,⟨powerIntervalFromScaled (95537455610796751/250000000000000000:ℚ) (2458089701869,2463047443036), powerIntervalFromScaled (426750263076256399/1000000000000000000:ℚ) (2887544929712,2892699932257)⟩⟩])

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549)⟩,⟨powerIntervalFromScaled (136515356111145551/1000000000000000000:ℚ) (547615554384,549904428247), powerIntervalFromScaled (10535235610842401/62500000000000000:ℚ) (744850185736,747633139575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12799002646398,12813499682839)⟩,⟨powerIntervalFromScaled (198534956095099/62500000000000000:ℚ) (2270208090,2297724991), powerIntervalFromScaled (37667558373454449/1000000000000000000:ℚ) (83703099244,84279957043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950), powerIntervalFromScaled (10987164879/8565824000:ℚ) (17206556271270,17249444913787)⟩,⟨powerIntervalFromScaled (394748639922145551/1000000000000000000:ℚ) (2577191112976,2582213626190), powerIntervalFromScaled (27526122737329901/62500000000000000:ℚ) (3023433056685,3028630659592)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (55/128:ℚ) (1572549976536,1585889520304)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14579333087959,14604569117516)⟩,⟨powerIntervalFromScaled (9005233949902389/62500000000000000:ℚ) (592459343030,594868415611), powerIntervalFromScaled (162416875726674511/1000000000000000000:ℚ) (705562272401,708253543077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12799002646398,12813499682839), powerIntervalFromScaled (46193589187/41115955200:ℚ) (12889779416858,12904797633862)⟩,⟨powerIntervalFromScaled (7560272638725489/1000000000000000000:ℚ) (8042470969,8125182043), powerIntervalFromScaled (1664306917210111/62500000000000000:ℚ) (50470597607,50855354842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (17206556271270,17249444913787), powerIntervalFromScaled (66155860337/51394944000:ℚ) (17339336518783,17383169088727)⟩,⟨powerIntervalFromScaled (25882903238239889/62500000000000000:ℚ) (2763795428048,2768903652588), powerIntervalFromScaled (440276872847774511/1000000000000000000:ℚ) (3022020281033,3027217486868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1572549976536,1585889520304), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14579333087959,14604569117516), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029)⟩,⟨powerIntervalFromScaled (28847895121107449/200000000000000000:ℚ) (593393674163,595805197809), powerIntervalFromScaled (20352360499863977/125000000000000000:ℚ) (708111192270,710808504839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46193589187/41115955200:ℚ) (12889779416858,12904797633862), powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310)⟩,⟨powerIntervalFromScaled (672512121623523/125000000000000000:ℚ) (4896301276,4950182395), powerIntervalFromScaled (4943178300912551/200000000000000000:ℚ) (45269889678,45622123393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66155860337/51394944000:ℚ) (17339336518783,17383169088727), powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648)⟩,⟨powerIntervalFromScaled (84047963737587449/200000000000000000:ℚ) (2823511066074,2828642835725), powerIntervalFromScaled (55840071320101477/125000000000000000:ℚ) (3086753746974,3091968179645)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (57/128:ℚ) (1700497901757,1714310367257)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14726339470817,14752508878727)⟩,⟨powerIntervalFromScaled (144262583088695367/1000000000000000000:ℚ) (593532349109,595944236365), powerIntervalFromScaled (81544185133615701/500000000000000000:ℚ) (709821478256,712522837436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310), powerIntervalFromScaled (232463094817/205579776000:ℚ) (13072375262900,13088450737571)⟩,⟨powerIntervalFromScaled (1658721924184299/500000000000000000:ℚ) (2418563623,2447656228), powerIntervalFromScaled (22920710306304633/1000000000000000000:ℚ) (40554505894,40876506066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648), powerIntervalFromScaled (22207200821/17131648000:ℚ) (17606555371293,17652301788433)⟩,⟨powerIntervalFromScaled (426255877751495367/1000000000000000000:ℚ) (2882666548719,2887819853636), powerIntervalFromScaled (226533830618915701/500000000000000000:ℚ) (3150936852293,3156166440063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1700497901757,1714310367257), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14726339470817,14752508878727), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084)⟩,⟨powerIntervalFromScaled (144152587034299567/1000000000000000000:ℚ) (592872320961,595282477183), powerIntervalFromScaled (163224819425164867/1000000000000000000:ℚ) (710687943103,713391350112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232463094817/205579776000:ℚ) (13072375262900,13088450737571), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472)⟩,⟨powerIntervalFromScaled (1372815636035133/1000000000000000000:ℚ) (667713716,676995580), powerIntervalFromScaled (21243833757400433/1000000000000000000:ℚ) (36300159537,36594203426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22207200821/17131648000:ℚ) (17606555371293,17652301788433), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17740994674629,17787711061904)⟩,⟨powerIntervalFromScaled (432174177081899567/1000000000000000000:ℚ) (2941235703294,2946408611914), powerIntervalFromScaled (459317658307164867/1000000000000000000:ℚ) (3214542488763,3219785242601)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (59/128:ℚ) (1833901779695,1848160361881)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14874144507467,14901259194409)⟩,⟨powerIntervalFromScaled (143909015769341511/1000000000000000000:ℚ) (591411600806,593817922284), powerIntervalFromScaled (163227723874819179/1000000000000000000:ℚ) (710706390241,713409840832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13256362193842,13273514883274)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19685721632058489/1000000000000000000:ℚ) (32482687508,32751033610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17740994674629,17787711061904), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17875987693242,17923682781825)⟩,⟨powerIntervalFromScaled (437994271613941511/1000000000000000000:ℚ) (2999192959039,3004383617255), powerIntervalFromScaled (465470082616419179/1000000000000000000:ℚ) (3277544138457,3282798151253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1833901779695,1848160361881), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14874144507467,14901259194409), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847)⟩,⟨powerIntervalFromScaled (71765702171549461/500000000000000000:ℚ) (589149270477,591549642533), powerIntervalFromScaled (32619316658054909/200000000000000000:ℚ) (709873622314,712575104776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13256362193842,13273514883274), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9123413509700539/500000000000000000:ℚ) (29078156897,29323039016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17875987693242,17923682781825), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910)⟩,⟨powerIntervalFromScaled (221857861460299461/500000000000000000:ℚ) (3056513330597,3061719960902), powerIntervalFromScaled (94304892439314909/200000000000000000:ℚ) (3339915858002,3345179303739)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (121/256:ℚ) (1937556773834,1952131111341)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847), powerIntervalFromScaled (82497839201/68526592000:ℚ) (14985522797930,15013354282235)⟩,⟨powerIntervalFromScaled (147004799399886771/1000000000000000000:ℚ) (610061323508,612516219201), powerIntervalFromScaled (39771063894214257/250000000000000000:ℚ) (684543648160,687184587093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683), powerIntervalFromScaled (156719736907/137053184000:ℚ) (13395266258099,13413240023809)⟩,⟨powerIntervalFromScaled (231792566435743/250000000000000000:ℚ) (376658917,382208921), powerIntervalFromScaled (12942091451113229/1000000000000000000:ℚ) (17617791511,17778947447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910), powerIntervalFromScaled (134873302367/102789888000:ℚ) (18079516195396,18128695761639)⟩,⟨powerIntervalFromScaled (453323604086286771/1000000000000000000:ℚ) (3153533700240,3158763861402), powerIntervalFromScaled (117654600879314257/250000000000000000:ℚ) (3330558209313,3335820347250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/256:ℚ) (1937556773834,1952131111341), powerIntervalFromScaled (61/128:ℚ) (1972797482947,1987473316007)⟩ ![
    ⟨⟨powerIntervalFromScaled (82497839201/68526592000:ℚ) (14985522797930,15013354282235), powerIntervalFromScaled (41295891653/34263296000:ℚ) (15022748856746,15050820770381)⟩,⟨powerIntervalFromScaled (146736901420206617/1000000000000000000:ℚ) (608440258538,610890965016), powerIntervalFromScaled (79447868604806827/500000000000000000:ℚ) (683360660645,685998739416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719736907/137053184000:ℚ) (13395266258099,13413240023809), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13441741815947,13459991790849)⟩,⟨powerIntervalFromScaled (93580371793173/500000000000000000:ℚ) (36494004,37156067), powerIntervalFromScaled (12288752562893383/1000000000000000000:ℚ) (16335605271,16486821351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134873302367/102789888000:ℚ) (18079516195396,18128695761639), powerIntervalFromScaled (13510617343/10278988800:ℚ) (18147636262027,18197315046829)⟩,⟨powerIntervalFromScaled (456136241166806617/1000000000000000000:ℚ) (3182115551861,3187351821608), powerIntervalFromScaled (236772582427206827/500000000000000000:ℚ) (3360815106410,3366081337178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (1972797482947,1987473316007), powerIntervalFromScaled (123/256:ℚ) (2008383616886,2023159015173)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (15022748856746,15050820770381), powerIntervalFromScaled (82685727411/68526592000:ℚ) (15060024913637,15088338006259)⟩,⟨powerIntervalFromScaled (146435266692555963/1000000000000000000:ℚ) (606616674913,609062661389), powerIntervalFromScaled (158673401271449757/1000000000000000000:ℚ) (681966288863,684600992613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13441741815947,13459991790849), powerIntervalFromScaled (471654359603/411159552000:ℚ) (13488304516901,13506831962487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11665437387344037/1000000000000000000:ℚ) (15141133156,15282958439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (18147636262027,18197315046829), powerIntervalFromScaled (45113014831/34263296000:ℚ) (18215895016763,18266075221652)⟩,⟨powerIntervalFromScaled (458924007220655963/1000000000000000000:ℚ) (3210524555494,3215766531503), powerIntervalFromScaled (476447122810749757/1000000000000000000:ℚ) (3390900401374,3396170313879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/256:ℚ) (2008383616886,2023159015173), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (82685727411/68526592000:ℚ) (15060024913637,15088338006259), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830)⟩,⟨powerIntervalFromScaled (18262479910118633/125000000000000000:ℚ) (604590814497,607031548160), powerIntervalFromScaled (79208593995191333/500000000000000000:ℚ) (680360567731,682991379812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (471654359603/411159552000:ℚ) (13488304516901,13506831962487), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1384025049081367/125000000000000000:ℚ) (14031158856,14164135514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45113014831/34263296000:ℚ) (18215895016763,18266075221652), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215)⟩,⟨powerIntervalFromScaled (57710856199193633/125000000000000000:ℚ) (3238757785215,3244005074476), powerIntervalFromScaled (239662110564441333/500000000000000000:ℚ) (3420811067736,3426084260597)⟩⟩]))

private theorem secondRLRRRRLChecked : secondRLRRRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (125/256:ℚ) (2080594300455,2095562914068)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830), powerIntervalFromScaled (82873615621/68526592000:ℚ) (15134727062561,15163524765048)⟩,⟨powerIntervalFromScaled (36432640906741427/250000000000000000:ℚ) (602362989083,604797934979), powerIntervalFromScaled (158127037997104423/1000000000000000000:ℚ) (678543598854,681170000703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370), powerIntervalFromScaled (94629901697/82231910400:ℚ) (13581691447633,13600777626114)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2627273917983573/250000000000000000:ℚ) (13002489552,13127152378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215), powerIntervalFromScaled (135804786619/102789888000:ℚ) (18352828762483,18404018424561)⟩,⟨powerIntervalFromScaled (116106179000941427/250000000000000000:ℚ) (3266812348224,3272064566984), powerIntervalFromScaled (482176403948404423/1000000000000000000:ℚ) (3450544111907,3455820193397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/256:ℚ) (2080594300455,2095562914068), powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988)⟩ ![
    ⟨⟨powerIntervalFromScaled (82873615621/68526592000:ℚ) (15134727062561,15163524765048), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15172153175029,15201194309854)⟩,⟨powerIntervalFromScaled (36331846135946807/250000000000000000:ℚ) (599933581119,602362202026), powerIntervalFromScaled (31560578463478021/200000000000000000:ℚ) (676515551116,679137022121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94629901697/82231910400:ℚ) (13581691447633,13600777626114), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13628515727084,13647883171296)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2494044237253193/250000000000000000:ℚ) (12051962940,12168838878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135804786619/102789888000:ℚ) (18352828762483,18404018424561), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18421503839279,18473201544670)⟩,⟨powerIntervalFromScaled (116784388633996807/250000000000000000:ℚ) (3294685384465,3299942158160), powerIntervalFromScaled (97000723159798021/200000000000000000:ℚ) (3480096572800,3485375160784)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988), powerIntervalFromScaled (127/256:ℚ) (2154193072089,2169346808884)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15172153175029,15201194309854), powerIntervalFromScaled (83061503831/68526592000:ℚ) (15209629326443,15238914646180)⟩,⟨powerIntervalFromScaled (36222561802965051/250000000000000000:ℚ) (597303044490,599724800794), powerIntervalFromScaled (157444692367648757/1000000000000000000:ℚ) (674276661323,676892678692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13628515727084,13647883171296), powerIntervalFromScaled (158214885789/137053184000:ℚ) (13675427248988,13695077227465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2368374395659949/250000000000000000:ℚ) (11176455325,11286063030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18421503839279,18473201544670), powerIntervalFromScaled (27254105749/20557977600:ℚ) (18490317775808,18542525738457)⟩,⟨powerIntervalFromScaled (117456328409215051/250000000000000000:ℚ) (3322374066262,3327635029457), powerIntervalFromScaled (487805801595348757/1000000000000000000:ℚ) (3509465521476,3514746243350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/256:ℚ) (2154193072089,2169346808884), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (83061503831/68526592000:ℚ) (15209629326443,15238914646180), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (18052387146549271/125000000000000000:ℚ) (594471905331,596886254907), powerIntervalFromScaled (157052379948395559/1000000000000000000:ℚ) (671827234872,674437273509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158214885789/137053184000:ℚ) (13675427248988,13695077227465), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1125138821638229/125000000000000000:ℚ) (10372890917,10475740349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27254105749/20557977600:ℚ) (18490317775808,18542525738457), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (59060992763611771/125000000000000000:ℚ) (3349875597956,3355140394280), powerIntervalFromScaled (490582906630895559/1000000000000000000:ℚ) (3538648060793,3543930553422)⟩⟩]))

private theorem secondRLRRRRRChecked : secondRLRRRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split secondRLRRRRL secondRLRRRRR

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRRLChecked secondRLRRRRRChecked

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (129/256:ℚ) (2229184124635,2244514648323)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (83249392041/68526592000:ℚ) (15284731786871,15314507737071)⟩,⟨powerIntervalFromScaled (143913880322763613/1000000000000000000:ℚ) (591440762907,593847160993), powerIntervalFromScaled (156625897239502759/1000000000000000000:ℚ) (669167646481,671771178849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (28008223897/24185856000:ℚ) (13769512119148,13789730978774)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8559068566536387/1000000000000000000:ℚ) (9638252441,9734844519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (45578756957/34263296000:ℚ) (18628362399032,18681597530407)⟩,⟨powerIntervalFromScaled (475125389105963613/1000000000000000000:ℚ) (3377187215571,3382455497651), powerIntervalFromScaled (493334876573102759/1000000000000000000:ℚ) (3567641325073,3572925234726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (129/256:ℚ) (2229184124635,2244514648323), powerIntervalFromScaled (65/128:ℚ) (2267203051940,2282618767352)⟩ ![
    ⟨⟨powerIntervalFromScaled (83249392041/68526592000:ℚ) (15284731786871,15314507737071), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15322358116245,15352380513451)⟩,⟨powerIntervalFromScaled (17921817863947789/125000000000000000:ℚ) (588210290534,590608189613), powerIntervalFromScaled (31233037358827137/200000000000000000:ℚ) (666298340937,668894836933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28008223897/24185856000:ℚ) (13769512119148,13789730978774), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13816685516822,13837190726837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1018427982589711/125000000000000000:ℚ) (8969593194,9060419505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45578756957/34263296000:ℚ) (18628362399032,18681597530407), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18697593171060,18751345220084)⟩,⟨powerIntervalFromScaled (59717200515960289/125000000000000000:ℚ) (3404306186469,3409577615865), powerIntervalFromScaled (99212331491487137/200000000000000000:ℚ) (3596442479773,3601727462062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2267203051940,2282618767352), powerIntervalFromScaled (131/256:ℚ) (2305571597790,2321070330419)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15322358116245,15352380513451), powerIntervalFromScaled (83437280251/68526592000:ℚ) (15360034525284,15390304124980)⟩,⟨powerIntervalFromScaled (142801031533479789/1000000000000000000:ℚ) (584781236561,587170086238), powerIntervalFromScaled (7783509576688907/50000000000000000:ℚ) (663219833913,665808760731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13816685516822,13837190726837), powerIntervalFromScaled (477634955131/411159552000:ℚ) (13863946255782,13884739091732)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7766228408820211/1000000000000000000:ℚ) (8364050652,8449593242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18697593171060,18751345220084), powerIntervalFromScaled (137202012997/102789888000:ℚ) (18766962973488,18821234166465)⟩,⟨powerIntervalFromScaled (480324537014979789/1000000000000000000:ℚ) (3431229809033,3436504056172), powerIntervalFromScaled (24938159784113907/50000000000000000:ℚ) (3625048721170,3630334440982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (131/256:ℚ) (2305571597790,2321070330419), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (83437280251/68526592000:ℚ) (15360034525284,15390304124980), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540)⟩,⟨powerIntervalFromScaled (71096646562263357/500000000000000000:ℚ) (581154425405,583533672286), powerIntervalFromScaled (15514085474281949/100000000000000000:ℚ) (659932712808,662513534817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477634955131/411159552000:ℚ) (13863946255782,13884739091732), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3707766912836643/500000000000000000:ℚ) (7818861682,7899592934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137202012997/102789888000:ℚ) (18766962973488,18821234166465), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150)⟩,⟨powerIntervalFromScaled (241443068972463357/500000000000000000:ℚ) (3457955412354,3463232156459), powerIntervalFromScaled (50143943800381949/100000000000000000:ℚ) (3653457276053,3658743407483)⟩⟩]))

private theorem secondRRLLLLLChecked : secondRRLLLLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (133/256:ℚ) (2383359579581,2399017703954)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540), powerIntervalFromScaled (83625168461/68526592000:ℚ) (15435537622969,15466303897003)⟩,⟨powerIntervalFromScaled (70775637478555687/500000000000000000:ℚ) (577330758644,579699846218), powerIntervalFromScaled (154577120064156673/1000000000000000000:ℚ) (656437637659,659009816267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835), powerIntervalFromScaled (159710034671/137053184000:ℚ) (13958729856052,13980101777493)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3547695695594313/500000000000000000:ℚ) (7331379394,7407762022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150), powerIntervalFromScaled (137667755123/102789888000:ℚ) (18906119839556,18961436011676)⟩,⟨powerIntervalFromScaled (242711178713105687/500000000000000000:ℚ) (3484480355923,3489759284950), powerIntervalFromScaled (504090331531456673/1000000000000000000:ℚ) (3681665401430,3686951627721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (133/256:ℚ) (2383359579581,2399017703954), powerIntervalFromScaled (67/128:ℚ) (2422780024947,2438514464626)⟩ ![
    ⟨⟨powerIntervalFromScaled (83625168461/68526592000:ℚ) (15435537622969,15466303897003), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15473364331899,15504380079233)⟩,⟨powerIntervalFromScaled (70437462317745303/500000000000000000:ℚ) (573311216175,575669584695), powerIntervalFromScaled (153978931493530211/1000000000000000000:ℚ) (652735342080,655298335606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159710034671/137053184000:ℚ) (13958729856052,13980101777493), powerIntervalFromScaled (239938839227/205579776000:ℚ) (14006252766524,14027916151013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3402926028104697/500000000000000000:ℚ) (6899091579,6971578734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137667755123/102789888000:ℚ) (18906119839556,18961436011676), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18975906988056,19031749001516)⟩,⟨powerIntervalFromScaled (243966573147095303/500000000000000000:ℚ) (3510802029337,3516082839901), powerIntervalFromScaled (506715823721830211/1000000000000000000:ℚ) (3709670384234,3714956397702)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2422780024947,2438514464626), powerIntervalFromScaled (135/256:ℚ) (2462552107788,2478360569824)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15473364331899,15504380079233), powerIntervalFromScaled (83813056671/68526592000:ℚ) (15511241161063,15542507140080)⟩,⟨powerIntervalFromScaled (547516367544599/3906250000000000:ℚ) (569096857437,571443943802), powerIntervalFromScaled (153346233374751757/1000000000000000000:ℚ) (648826634267,651379897813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (14006252766524,14027916151013), powerIntervalFromScaled (96125050579/82231910400:ℚ) (14053863116612,14075819246676)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6677444034351757/1000000000000000000:ℚ) (6710039138,6780810491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18975906988056,19031749001516), powerIntervalFromScaled (46044499083/34263296000:ℚ) (19045833336674,19102203430082)⟩,⟨powerIntervalFromScaled (15325576740847417/31250000000000000:ℚ) (3536917852020,3542200249328), powerIntervalFromScaled (509315862374951757/1000000000000000000:ℚ) (3737469541049,3742755043018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (135/256:ℚ) (2462552107788,2478360569824), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (83813056671/68526592000:ℚ) (15511241161063,15542507140080), powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389)⟩,⟨powerIntervalFromScaled (139419019579704321/1000000000000000000:ℚ) (564688822702,567024060343), powerIntervalFromScaled (38169742598938757/250000000000000000:ℚ) (644712398054,647255383377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96125050579/82231910400:ℚ) (14053863116612,14075819246676), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1747892607313757/250000000000000000:ℚ) (7175423718,7250405360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46044499083/34263296000:ℚ) (19045833336674,19102203430082), powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724)⟩,⟨powerIntervalFromScaled (492878237140804321/1000000000000000000:ℚ) (3562825272938,3568108970718), powerIntervalFromScaled (127972598907313757/250000000000000000:ℚ) (3765060217838,3770344918571)⟩⟩]))

private theorem secondRRLLLLRChecked : secondRRLLLLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLLL : SmallRowFastTree := .split secondRRLLLLL secondRRLLLLR

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLLChecked secondRRLLLLRChecked

private def secondRRLLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (137/256:ℚ) (2543153171300,2559102682336)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389), powerIntervalFromScaled (84000944881/68526592000:ℚ) (15587145220555,15618913940992)⟩,⟨powerIntervalFromScaled (4332480052295363/31250000000000000:ℚ) (560088334433,562411153197), powerIntervalFromScaled (151977087582833969/1000000000000000000:ℚ) (640393594024,642925749406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724), powerIntervalFromScaled (482120401777/411159552000:ℚ) (14149346233617,14171891709369)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7274864420533969/1000000000000000000:ℚ) (7603449040,7682264285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724), powerIntervalFromScaled (1108793915/822319104:ℚ) (19186103803335,19243536784730)⟩,⟨powerIntervalFromScaled (15478513824526613/31250000000000000:ℚ) (3588521770335,3593806490765), powerIntervalFromScaled (514439371956633969/1000000000000000000:ℚ) (3792439789677,3797723408309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (137/256:ℚ) (2543153171300,2559102682336), powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876)⟩ ![
    ⟨⟨powerIntervalFromScaled (84000944881/68526592000:ℚ) (15587145220555,15618913940992), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15625172471093,15657193702712)⟩,⟨powerIntervalFromScaled (34456291315002589/250000000000000000:ℚ) (555296698723,557606524763), powerIntervalFromScaled (1512405302968703/10000000000000000:ℚ) (635871260681,638392030803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (482120401777/411159552000:ℚ) (14149346233617,14171891709369), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14197219049447,14220061128789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (75272729045703/10000000000000000:ℚ) (7991314828,8073573773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1108793915/822319104:ℚ) (19186103803335,19243536784730), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326)⟩,⟨powerIntervalFromScaled (124430255884502589/250000000000000000:ℚ) (3614004851472,3619290325107), powerIntervalFromScaled (5169627401582703/10000000000000000:ℚ) (3819605660508,3824887924969)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876), powerIntervalFromScaled (139/256:ℚ) (2625166711420,2641247750464)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15625172471093,15657193702712), powerIntervalFromScaled (84188833091/68526592000:ℚ) (15663249882284,15695524386362)⟩,⟨powerIntervalFromScaled (4280511860538287/31250000000000000:ℚ) (550315306818,552611562477), powerIntervalFromScaled (150469244228609987/1000000000000000000:ℚ) (631146515682,633655341500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14197219049447,14220061128789), powerIntervalFromScaled (161205183553/137053184000:ℚ) (14245179402719,14268319375130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7748743105409987/1000000000000000000:ℚ) (8336595372,8421896926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326), powerIntervalFromScaled (139064981501/102789888000:ℚ) (19326931577101,19385436437676)⟩,⟨powerIntervalFromScaled (15628247906400787/31250000000000000:ℚ) (3639272052379,3644558018081), powerIntervalFromScaled (519460449360009987/1000000000000000000:ℚ) (3846555262884,3851835909834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (139/256:ℚ) (2625166711420,2641247750464), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (84188833091/68526592000:ℚ) (15663249882284,15695524386362), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15701377464208,15733906002745)⟩,⟨powerIntervalFromScaled (34023238502158529/250000000000000000:ℚ) (545145636710,547427740419), powerIntervalFromScaled (7483158769718901/50000000000000000:ℚ) (626220557142,628716875760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161205183553/137053184000:ℚ) (14245179402719,14268319375130), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (396961128518901/50000000000000000:ℚ) (8637208025,8725141673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139064981501/102789888000:ℚ) (19326931577101,19385436437676), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885)⟩,⟨powerIntervalFromScaled (125615280872583529/250000000000000000:ℚ) (3664320937603,3669607142464), powerIntervalFromScaled (26096622450418901/50000000000000000:ℚ) (3873286057737,3878564832493)⟩⟩]))

private theorem secondRRLLLRLChecked : secondRRLLLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (141/256:ℚ) (2708596623115,2724799439038)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15701377464208,15733906002745), powerIntervalFromScaled (84376721301/68526592000:ℚ) (15739555226940,15772338562656)⟩,⟨powerIntervalFromScaled (67587419239961889/500000000000000000:ℚ) (539789254830,542056620998), powerIntervalFromScaled (74411135065940211/500000000000000000:ℚ) (621094664995,623577909545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505), powerIntervalFromScaled (485110699541/411159552000:ℚ) (14341362819076,14365102452994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4049329582840211/500000000000000000:ℚ) (8891388769,8981536117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885), powerIntervalFromScaled (46510241209/34263296000:ℚ) (19468316994602,19527902749993)⟩,⟨powerIntervalFromScaled (252396273998611889/500000000000000000:ℚ) (3689149099979,3694435299250), powerIntervalFromScaled (262189344432790211/500000000000000000:ℚ) (3899795534139,3905072190600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (141/256:ℚ) (2708596623115,2724799439038), powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467)⟩ ![
    ⟨⟨powerIntervalFromScaled (84376721301/68526592000:ℚ) (15739555226940,15772338562656), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15777783180542,15810822076878)⟩,⟨powerIntervalFromScaled (134221983055005877/1000000000000000000:ℚ) (534247817839,536499856751), powerIntervalFromScaled (29589295019148913/200000000000000000:ℚ) (615770202440,618239801958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (485110699541/411159552000:ℚ) (14341362819076,14365102452994), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14389585930826,14413627336643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1645400214448913/200000000000000000:ℚ) (9097673361,9189609522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46510241209/34263296000:ℚ) (19468316994602,19527902749993), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983)⟩,⟨powerIntervalFromScaled (507098159821205877/1000000000000000000:ℚ) (3713754160395,3719040117412), powerIntervalFromScaled (105359823801248913/200000000000000000:ℚ) (3926081209084,3931355509660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467), powerIntervalFromScaled (143/256:ℚ) (2793446756217,2809761369900)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15777783180542,15810822076878), powerIntervalFromScaled (84564609511/68526592000:ℚ) (15816061335068,15849356556186)⟩,⟨powerIntervalFromScaled (1332343381319469/10000000000000000:ℚ) (528523074504,530759192221), powerIntervalFromScaled (147035737253746717/1000000000000000000:ℚ) (610248617459,612703996763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14389585930826,14413627336643), powerIntervalFromScaled (486605848423/411159552000:ℚ) (14437896677350,14462241151469)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8324196782046717/1000000000000000000:ℚ) (9254883021,9348177880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983), powerIntervalFromScaled (139996465753/102789888000:ℚ) (19610260391547,19670936081774)⟩,⟨powerIntervalFromScaled (5093779125475469/10000000000000000:ℚ) (3738133767574,3743419253681), powerIntervalFromScaled (529193689812546717/1000000000000000000:ℚ) (3952140627265,3957412342803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (143/256:ℚ) (2793446756217,2809761369900), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (84564609511/68526592000:ℚ) (15816061335068,15849356556186), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343)⟩,⟨powerIntervalFromScaled (132211854399295661/1000000000000000000:ℚ) (522616867696,524836465957), powerIntervalFromScaled (146090003882465127/1000000000000000000:ℚ) (604531444409,606972023986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (486605848423/411159552000:ℚ) (14437896677350,14462241151469), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8390195093465127/1000000000000000000:ℚ) (9362113921,9456333310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139996465753/102789888000:ℚ) (19610260391547,19670936081774), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227)⟩,⟨powerIntervalFromScaled (511631760047195661/1000000000000000000:ℚ) (3762285597856,3767570392329), powerIntervalFromScaled (531562351970865127/1000000000000000000:ℚ) (3977971360865,3983240270576)⟩⟩]))

private theorem secondRRLLLRRChecked : secondRRLLLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split secondRRLLLRL secondRRLLLRR

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLLRLChecked secondRRLLLRRChecked

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (145/256:ℚ) (2879720916572,2896137123004)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343), powerIntervalFromScaled (84752497721/68526592000:ℚ) (15892768287065,15926578453105)⟩,⟨powerIntervalFromScaled (32788620708090481/250000000000000000:ℚ) (516531136491,518733612620), powerIntervalFromScaled (14510922256383311/100000000000000000:ℚ) (598620305715,601045501601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453), powerIntervalFromScaled (32540066487/27410636800:ℚ) (14534781171712,14559735678547)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (842494510803311/100000000000000000:ℚ) (9418729966,9513436773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227), powerIntervalFromScaled (140462207879/102789888000:ℚ) (19752762102728,19814536792141)⟩,⟨powerIntervalFromScaled (128464914118240481/250000000000000000:ℚ) (3786207354986,3791491244961), powerIntervalFromScaled (53390505646743311/100000000000000000:ℚ) (4003571009352,4008836900733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (145/256:ℚ) (2879720916572,2896137123004), powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440)⟩ ![
    ⟨⟨powerIntervalFromScaled (84752497721/68526592000:ℚ) (15892768287065,15926578453105), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15931197104597,15965265892218)⟩,⟨powerIntervalFromScaled (3251554367246791/25000000000000000:ℚ) (510267918397,512452665213), powerIntervalFromScaled (36023335295223033/250000000000000000:ℚ) (592516913634,594926137303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32540066487/27410636800:ℚ) (14534781171712,14559735678547), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14583354967970,14608616442667)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2107099056448033/250000000000000000:ℚ) (9424358515,9519113752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140462207879/102789888000:ℚ) (19752762102728,19814536792141), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255)⟩,⟨powerIntervalFromScaled (12901538906404291/25000000000000000:ℚ) (3809896769919,3815179550310), powerIntervalFromScaled (134055438646148033/250000000000000000:ℚ) (4028937199279,4034199868040)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15931197104597,15965265892218), powerIntervalFromScaled (21258582509/17131648000:ℚ) (16008205472820,16042793805425)⟩,⟨powerIntervalFromScaled (61962324623972957/500000000000000000:ℚ) (475526792362,477611148478), powerIntervalFromScaled (1147822300895763/7812500000000000:ℚ) (609555643420,612009232982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14583354967970,14608616442667), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415824503817427/31250000000000000:ℚ) (18345820768,18512559814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741)⟩,⟨powerIntervalFromScaled (256613590920572957/500000000000000000:ℚ) (3779411392645,3784695561709), powerIntervalFromScaled (2131805162290069/3906250000000000:ℚ) (4133705450922,4138952396021)⟩⟩])

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (16008205472820,16042793805425), powerIntervalFromScaled (42611109123/34263296000:ℚ) (16085414885264,16120525836733)⟩,⟨powerIntervalFromScaled (60742327088621909/500000000000000000:ℚ) (461931011957,463975099619), powerIntervalFromScaled (144723733490765133/1000000000000000000:ℚ) (596301980789,598721120357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14778527710347,14805030106655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13174160482965133/1000000000000000000:ℚ) (18080504360,18245213678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401)⟩,⟨powerIntervalFromScaled (258710165387671909/500000000000000000:ℚ) (3824538479377,3829820468127), powerIntervalFromScaled (550273469557565133/1000000000000000000:ℚ) (4183867484998,4189105546120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (42611109123/34263296000:ℚ) (16085414885264,16120525836733), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758)⟩,⟨powerIntervalFromScaled (118903950743356299/1000000000000000000:ℚ) (447686911082,449688191505), powerIntervalFromScaled (142384994647357819/1000000000000000000:ℚ) (582297679756,584679957167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14778527710347,14805030106655), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12915953904257819/1000000000000000000:ℚ) (17565913757,17726670213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001)⟩,⟨powerIntervalFromScaled (521508581647556299/1000000000000000000:ℚ) (3868698463868,3873977578813), powerIntervalFromScaled (554700042171657819/1000000000000000000:ℚ) (4233052969581,4238281481226)⟩⟩])

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758), powerIntervalFromScaled (42798997333/34263296000:ℚ) (16240437162219,16276602595963)⟩,⟨powerIntervalFromScaled (116182163067954129/1000000000000000000:ℚ) (432817036206,434772931947), powerIntervalFromScaled (13990463375695211/100000000000000000:ℚ) (567560236248,569903197802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327), powerIntervalFromScaled (82471527879/68526592000:ℚ) (14975105699671,15002869980201)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1253137218075211/100000000000000000:ℚ) (16808189485,16963085531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356)⟩,⟨powerIntervalFromScaled (525491583753154129/1000000000000000000:ℚ) (3911874586022,3917150191369), powerIntervalFromScaled (55902146209625211/100000000000000000:ℚ) (4281244068546,4286462427944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (42798997333/34263296000:ℚ) (16240437162219,16276602595963), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16318250186071,16354947494657)⟩,⟨powerIntervalFromScaled (22663783875664699/200000000000000000:ℚ) (417345943903,419253838400), powerIntervalFromScaled (27456450202125741/200000000000000000:ℚ) (552108792003,554409940950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (14975105699671,15002869980201), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2642845375295301/200000000000000000:ℚ) (18160772119,18326096093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346)⟩,⟨powerIntervalFromScaled (105873798083584699/200000000000000000:ℚ) (3954050501491,3959322017851), powerIntervalFromScaled (112647471275905741/200000000000000000:ℚ) (4328423356650,4333631022486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16318250186071,16354947494657), powerIntervalFromScaled (42986885543/34263296000:ℚ) (16396264572830,16433496853001)⟩,⟨powerIntervalFromScaled (110313851910059121/1000000000000000000:ℚ) (401300334420,403157571860), powerIntervalFromScaled (67258725457217029/500000000000000000:ℚ) (535964220220,538221015398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458), powerIntervalFromScaled (248909732519/205579776000:ℚ) (15173090469991,15202137706780)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14118952534440879/1000000000000000000:ℚ) (20002672235,20181964001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912)⟩,⟨powerIntervalFromScaled (533140458901959121/1000000000000000000:ℚ) (3995210276815,4000477179886), powerIntervalFromScaled (283673678152767029/500000000000000000:ℚ) (4374573814751,4379770305874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (42986885543/34263296000:ℚ) (16396264572830,16433496853001), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002)⟩,⟨powerIntervalFromScaled (53583298407208537/500000000000000000:ℚ) (384709204082,386513089673), powerIntervalFromScaled (65804921093418601/500000000000000000:ℚ) (519149221458,521359076121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248909732519/205579776000:ℚ) (15173090469991,15202137706780), powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7575406734741463/500000000000000000:ℚ) (22170400764,22365818057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066)⟩,⟨powerIntervalFromScaled (268402825153258537/500000000000000000:ℚ) (4035338384857,4040600204097), powerIntervalFromScaled (285675548646618601/500000000000000000:ℚ) (4419678825320,4424863719442)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16631516702966,16670372535257)⟩,⟨powerIntervalFromScaled (92602352347461121/1000000000000000000:ℚ) (310881889108,312435178616), powerIntervalFromScaled (136475362335697333/1000000000000000000:ℚ) (547381547779,549669780909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27584600299438879/1000000000000000000:ℚ) (53134449902,53535560682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570)⟩,⟨powerIntervalFromScaled (529089787764661121/1000000000000000000:ℚ) (3951008766754,3956280599708), powerIntervalFromScaled (590149072366997333/1000000000000000000:ℚ) (4633384075002,4638505152309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16631516702966,16670372535257), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16789359721222,16829313509491)⟩,⟨powerIntervalFromScaled (85266492248759881/1000000000000000000:ℚ) (275619392940,277044386332), powerIntervalFromScaled (64991802721387959/500000000000000000:ℚ) (509818334976,512001804912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30614310355040119/1000000000000000000:ℚ) (61857793694,62311154212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568)⟩,⟨powerIntervalFromScaled (535558596933959881/1000000000000000000:ℚ) (4021670950788,4026934566179), powerIntervalFromScaled (298868143825237959/500000000000000000:ℚ) (4720533673257,4725624626310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16789359721222,16829313509491), powerIntervalFromScaled (21822247139/17131648000:ℚ) (16948010086008,16989074353395)⟩,⟨powerIntervalFromScaled (77354799324573317/1000000000000000000:ℚ) (239121725658,240407051276), powerIntervalFromScaled (122914551903460869/1000000000000000000:ℚ) (469883438449,471951148774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34159466633826683/1000000000000000000:ℚ) (72578793079,73093950978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238)⟩,⟨powerIntervalFromScaled (541595611683273317/1000000000000000000:ℚ) (4087970643107,4093224926733), powerIntervalFromScaled (604892934387760869/1000000000000000000:ℚ) (4803204085035,4808264326850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (21822247139/17131648000:ℚ) (16948010086008,16989074353395), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301)⟩,⟨powerIntervalFromScaled (68864549791774001/1000000000000000000:ℚ) (201820939229,202955183425), powerIntervalFromScaled (57632621619573523/500000000000000000:ℚ) (427843343823,429783896253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38222705075525999/1000000000000000000:ℚ) (85508668519,86095331358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392)⟩,⟨powerIntervalFromScaled (547198304646074001/1000000000000000000:ℚ) (4149804648818,4155048837382), powerIntervalFromScaled (305808131874123523/500000000000000000:ℚ) (4881278919195,4886308281085)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17428811520547,17473282814765)⟩,⟨powerIntervalFromScaled (8527763010229767/250000000000000000:ℚ) (72428788562,72943098441), powerIntervalFromScaled (30813806576305251/250000000000000000:ℚ) (471784397747,473857726037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17122157488320233/250000000000000000:ℚ) (200215877438,201343409560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575)⟩,⟨powerIntervalFromScaled (131670544874329767/250000000000000000:ℚ) (3924809979422,3930084399762), powerIntervalFromScaled (162198292196555251/250000000000000000:ℚ) (5320059425149,5324882684896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17428811520547,17473282814765), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (6438350268610057/500000000000000000:ℚ) (17488094191,17648250987), powerIntervalFromScaled (105194074135842107/1000000000000000000:ℚ) (374423777317,376194073355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40282901759689943/500000000000000000:ℚ) (253737717347,255079875437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (267178319538060057/500000000000000000:ℚ) (4008511562385,4013776844148), powerIntervalFromScaled (660509175982342107/1000000000000000000:ℚ) (5460777443808,5465523391088)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118118434609101391/1000000000000000000:ℚ) (443379220356,445367427431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9595865473995567/62500000000000000:ℚ) (649984914738,652541065127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315)⟩,⟨powerIntervalFromScaled (30092311346504433/62500000000000000:ℚ) (3443245382775,3448520789374), powerIntervalFromScaled (734765091193001391/1000000000000000000:ℚ) (6378943431400,6383062767385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129343307892506819/1000000000000000000:ℚ) (506159119777,508332175753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193851865076306819/1000000000000000000:ℚ) (913316602584,916460627947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771)⟩,⟨powerIntervalFromScaled (482349355433193181/1000000000000000000:ℚ) (3452349673367,3457625918390), powerIntervalFromScaled (375551249812789859/500000000000000000:ℚ) (6586891276786,6590841300111)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173479211301862769/500000000000000000:ℚ) (2134988421004,2139727434881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195476143719212769/500000000000000000:ℚ) (2541116435582,2546120181991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (163898160459737231/500000000000000000:ℚ) (1965188025720,1969784523720), powerIntervalFromScaled (224746639492707311/250000000000000000:ℚ) (8561287247062,8563197031238)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T34Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T34Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T34Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T34Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T34Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T34Pack4Fast.wy smallRowParametersB8T34Pack4Fast.wz smallRowParametersB8T34Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T35Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9170898273129/8000000000000:ℚ),(4785794273129/8000000000000:ℚ),(-168073/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706)⟩,⟨powerIntervalFromScaled (77771797809087231/500000000000000000:ℚ) (662433220510,665020209974), powerIntervalFromScaled (968299090802801391/1000000000000000000:ℚ) (9540955594397,9541599399030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (273875517/1070728000:ℚ) (504945110027,511876781120)⟩,⟨powerIntervalFromScaled (25247255501237231/500000000000000000:ℚ) (128351824735,129157081038), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (85843723/377904000:ℚ) (389364409824,395178202431)⟩,⟨powerIntervalFromScaled (19468220491087231/500000000000000000:ℚ) (87847757450,88447040897), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706), powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178)⟩,⟨powerIntervalFromScaled (272749140257310057/500000000000000000:ℚ) (4131011529310,4136258926885), powerIntervalFromScaled (1037425994203002759/1000000000000000000:ℚ) (10549781973920,10550593925149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (504945110027,511876781120), powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076)⟩,⟨powerIntervalFromScaled (263509532369260057/500000000000000000:ℚ) (3928472552713,3933746626397), powerIntervalFromScaled (931742801644402759/1000000000000000000:ℚ) (9020106468347,9021442304538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (389364409824,395178202431), powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057)⟩,⟨powerIntervalFromScaled (262685252888410057/500000000000000000:ℚ) (3910559869908,3915835592262), powerIntervalFromScaled (920072943775502759/1000000000000000000:ℚ) (8855782998426,8857328328913)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178), powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253)⟩,⟨powerIntervalFromScaled (109174795450349271/125000000000000000:ℚ) (8208155453830,8210483052748), powerIntervalFromScaled (1094014882555885881/1000000000000000000:ℚ) (11398351788018,11400497251963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076), powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656)⟩,⟨powerIntervalFromScaled (107892974145311771/125000000000000000:ℚ) (8067955549324,8070443036611), powerIntervalFromScaled (1075222377345685881/1000000000000000000:ℚ) (11114273431908,11115961990684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057), powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249)⟩,⟨powerIntervalFromScaled (104555697362899271/125000000000000000:ℚ) (7706526013686,7709409419020), powerIntervalFromScaled (1073525270034685881/1000000000000000000:ℚ) (11088729833370,11090377816929)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253), powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028)⟩,⟨powerIntervalFromScaled (1055275242844731759/1000000000000000000:ℚ) (10815212116285,10816430977650), powerIntervalFromScaled (1093536256782529659/1000000000000000000:ℚ) (11391088753790,11393222407915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656), powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697)⟩,⟨powerIntervalFromScaled (1043072312877831759/1000000000000000000:ℚ) (10633522773889,10634462074368), powerIntervalFromScaled (1083449390808529659/1000000000000000000:ℚ) (11238361071281,11240247938958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249), powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219)⟩,⟨powerIntervalFromScaled (1004299414425631759/1000000000000000000:ℚ) (10062687599747,10062778025621), powerIntervalFromScaled (1057065143454329659/1000000000000000000:ℚ) (10841942972611,10843203336815)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028), powerIntervalFromScaled (80847089/428291200:ℚ) (259583011791,263947172864)⟩,⟨powerIntervalFromScaled (107196390231095459/100000000000000000:ℚ) (11065245565704,11066856319998), powerIntervalFromScaled (1091164125963775853/1000000000000000000:ℚ) (11355113652342,11357188908749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697), powerIntervalFromScaled (1154074879/5139494400:ℚ) (379644194733,385357332813)⟩,⟨powerIntervalFromScaled (105982288631605459/100000000000000000:ℚ) (10883168306737,10884492864174), powerIntervalFromScaled (1079114723671175853/1000000000000000000:ℚ) (11172927668179,11174709717070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219), powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424)⟩,⟨powerIntervalFromScaled (101428287165495459/100000000000000000:ℚ) (10208723990714,10209027246892), powerIntervalFromScaled (1040703597337475853/1000000000000000000:ℚ) (10598366980362,10599252701388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (259583011791,263947172864), powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328)⟩,⟨powerIntervalFromScaled (1070683719130092109/1000000000000000000:ℚ) (11046002195928,11047582497495), powerIntervalFromScaled (1089862465756274121/1000000000000000000:ℚ) (11335388186007,11337431492078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (379644194733,385357332813), powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895)⟩,⟨powerIntervalFromScaled (1059352534073392109/1000000000000000000:ℚ) (10876133570336,10877447157830), powerIntervalFromScaled (1077856347462074121/1000000000000000000:ℚ) (11153954460042,11155706218534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243)⟩,⟨powerIntervalFromScaled (1006555570138592109/1000000000000000000:ℚ) (10095632562460,10095770736586), powerIntervalFromScaled (1032694546129774121/1000000000000000000:ℚ) (10479769700911,10480475915049)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328), powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428)⟩,⟨powerIntervalFromScaled (8204978699023263/7812500000000000:ℚ) (10740084891694,10741187619367), powerIntervalFromScaled (1088352389296612827/1000000000000000000:ℚ) (11312517838353,11314524162061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895), powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586)⟩,⟨powerIntervalFromScaled (16295314718112151/15625000000000000:ℚ) (10630966232987,10631901631499), powerIntervalFromScaled (1077132544485312827/1000000000000000000:ℚ) (11143045877572,11144780241740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1401998825133,1414632981219)⟩,⟨powerIntervalFromScaled (30440877218621177/31250000000000000:ℚ) (9624563893142,9625092753202), powerIntervalFromScaled (1024724926416112827/1000000000000000000:ℚ) (10362172476606,10362702605997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (531584228423362769/500000000000000000:ℚ) (10933246830812,10934649669516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (527943764841612769/500000000000000000:ℚ) (10824353844492,10825586888785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1401998825133,1414632981219), powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616)⟩,⟨powerIntervalFromScaled (936222151790645347/1000000000000000000:ℚ) (9083432087856,9084686040566), powerIntervalFromScaled (493745058743462769/500000000000000000:ℚ) (9818041169345,9818300058558)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050)⟩,⟨powerIntervalFromScaled (185031592479/200000000000:ℚ) (8927268422539,8928723149632), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864)⟩,⟨powerIntervalFromScaled (594081796071/625000000000:ℚ) (9286648171899,9287635101126), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687)⟩,⟨powerIntervalFromScaled (8216781321313/10000000000000:ℚ) (7508861289005,7511951006175), powerIntervalFromScaled (29764166137516323/31250000000000000:ℚ) (9314058745929,9315009166795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050), powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065)⟩,⟨powerIntervalFromScaled (798583377158125879/1000000000000000000:ℚ) (7202993924654,7206388104898), powerIntervalFromScaled (981552102509568241/1000000000000000000:ℚ) (9732040076812,9732419650130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421)⟩,⟨powerIntervalFromScaled (864463616122525879/1000000000000000000:ℚ) (8085957472023,8088424623621), powerIntervalFromScaled (1006847782323168241/1000000000000000000:ℚ) (10099901988075,10100046361366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949)⟩,⟨powerIntervalFromScaled (685258380669725879/1000000000000000000:ℚ) (5761800122784,5766363375832), powerIntervalFromScaled (878251826349768241/1000000000000000000:ℚ) (8274775993322,8277026408641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065), powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250)⟩,⟨powerIntervalFromScaled (662827341136914119/1000000000000000000:ℚ) (5488756937638,5493486888035), powerIntervalFromScaled (184261816849921793/200000000000000000:ℚ) (8873144086209,8874667488412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809)⟩,⟨powerIntervalFromScaled (785181612081014119/1000000000000000000:ℚ) (7027345021424,7030905670938), powerIntervalFromScaled (197426885368081793/200000000000000000:ℚ) (9812882956252,9813149114458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750)⟩,⟨powerIntervalFromScaled (547154222686914119/1000000000000000000:ℚ) (4149317000872,4154561274251), powerIntervalFromScaled (161589319014881793/200000000000000000:ℚ) (7326518227525,7329791649876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (16288475859786971/31250000000000000:ℚ) (3865697534949,3870976868199), powerIntervalFromScaled (107385030092113229/125000000000000000:ℚ) (8012609421464,8015159068539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701)⟩,⟨powerIntervalFromScaled (22396984921405721/31250000000000000:ℚ) (6151507033331,6155800399903), powerIntervalFromScaled (122694300707700729/125000000000000000:ℚ) (9732073387530,9732452914315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651)⟩,⟨powerIntervalFromScaled (12850331062186971/31250000000000000:ℚ) (2735454955530,2740551359664), powerIntervalFromScaled (92896286200100729/125000000000000000:ℚ) (6485665555331,6489699192680)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997)⟩,⟨powerIntervalFromScaled (375469747667897241/1000000000000000000:ℚ) (2395663663171,2400584167362), powerIntervalFromScaled (397704869457741463/500000000000000000:ℚ) (7161275825623,7164710105782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602)⟩,⟨powerIntervalFromScaled (661277898407397241/1000000000000000000:ℚ) (5470050687798,5474791355974), powerIntervalFromScaled (495687039250691463/500000000000000000:ℚ) (9874421666766,9874600851238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785)⟩,⟨powerIntervalFromScaled (279057404389097241/1000000000000000000:ℚ) (1553905260068,1558065038525), powerIntervalFromScaled (342501149261991463/500000000000000000:ℚ) (5758659494545,5763224772285)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034)⟩,⟨powerIntervalFromScaled (383677317086602667/1000000000000000000:ℚ) (2472435082171,2477401056333), powerIntervalFromScaled (626584287176025999/1000000000000000000:ℚ) (5056509530442,5061463102030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075)⟩,⟨powerIntervalFromScaled (721986071582502667/1000000000000000000:ℚ) (6217757532715,6222001431440), powerIntervalFromScaled (913493337510425999/1000000000000000000:ℚ) (8763555291747,8765216291672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12318228039585,12330014818633)⟩,⟨powerIntervalFromScaled (297560409326702667/1000000000000000000:ℚ) (1706458996361,1710797088393), powerIntervalFromScaled (530626486723525999/1000000000000000000:ℚ) (3967759240554,3973029288413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034), powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831)⟩,⟨powerIntervalFromScaled (79639237197044749/250000000000000000:ℚ) (1884912738261,1889434624402), powerIntervalFromScaled (291918684010239943/500000000000000000:ℚ) (4561275794082,4566420019417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136)⟩,⟨powerIntervalFromScaled (178501686964419749/250000000000000000:ℚ) (6117771992160,6122090155279), powerIntervalFromScaled (461108176406639943/500000000000000000:ℚ) (8885893104149,8887400372411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12318228039585,12330014818633), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266)⟩,⟨powerIntervalFromScaled (61249177436169749/250000000000000000:ℚ) (1285163943825,1288955703378), powerIntervalFromScaled (249090823779489943/500000000000000000:ℚ) (3618884764857,3624170353236)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963)⟩,⟨powerIntervalFromScaled (252901911042198609/1000000000000000000:ℚ) (1346098786322,1349980527871), powerIntervalFromScaled (33806462002514317/62500000000000000:ℚ) (4080351259877,4085606694930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218)⟩,⟨powerIntervalFromScaled (710108635616698609/1000000000000000000:ℚ) (6069112088424,6073465547875), powerIntervalFromScaled (58447388555483067/62500000000000000:ℚ) (9068378379121,9069651854625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15310836997491,15340783887675)⟩,⟨powerIntervalFromScaled (194195802070998609/1000000000000000000:ℚ) (915681310598,918830064685), powerIntervalFromScaled (29236085325633067/62500000000000000:ℚ) (3301269957927,3306527758098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963), powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191)⟩,⟨powerIntervalFromScaled (93385394966210141/500000000000000000:ℚ) (865061549159,868107121362), powerIntervalFromScaled (497818410569406819/1000000000000000000:ℚ) (3615036410273,3620321908952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268)⟩,⟨powerIntervalFromScaled (355006470312360141/500000000000000000:ℚ) (6067919071026,6072273388841), powerIntervalFromScaled (952491118851906819/1000000000000000000:ℚ) (9314597995511,9315547696985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15310836997491,15340783887675), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381)⟩,⟨powerIntervalFromScaled (72626581056710141/500000000000000000:ℚ) (599486680834,601914136691), powerIntervalFromScaled (439489281148606819/1000000000000000000:ℚ) (3014137762906,3019332735869)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191), powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598)⟩,⟨powerIntervalFromScaled (30053912619367689/250000000000000000:ℚ) (454909259785,456932325544), powerIntervalFromScaled (45461725421737337/100000000000000000:ℚ) (3166669624071,3171902638676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268), powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992)⟩,⟨powerIntervalFromScaled (178554334234517689/250000000000000000:ℚ) (6120404240262,6124720478160), powerIntervalFromScaled (97469325985627337/100000000000000000:ℚ) (9632999191022,9633516396257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642)⟩,⟨powerIntervalFromScaled (24563927818267689/250000000000000000:ℚ) (338950760728,340602014287), powerIntervalFromScaled (41338668755477337/100000000000000000:ℚ) (2756596648647,2761701910402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (205665633422912769/500000000000000000:ℚ) (2736626003589,2741722904474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (500725678899862769/500000000000000000:ℚ) (10021147785935,10021178228208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (194766733900612769/500000000000000000:ℚ) (2527675275861,2532671842310)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T35Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T35Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286671351404562769/500000000000000000:ℚ) (4442169808963,4447348673075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2654908779205,2671034601807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089), powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308673557088302759/1000000000000000000:ℚ) (1800216971870,1804654804523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2654908779205,2671034601807), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (77850711665510057/500000000000000000:ℚ) (663413940213,666003344890), powerIntervalFromScaled (615064245611902759/1000000000000000000:ℚ) (4921471955003,4926484719146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (39482080961160057/500000000000000000:ℚ) (246413211713,247727045598), powerIntervalFromScaled (583612175441802759/1000000000000000000:ℚ) (4558709651874,4563854670986)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913)⟩,⟨powerIntervalFromScaled (8961937792099271/125000000000000000:ℚ) (214036678047,215221413376), powerIntervalFromScaled (1065386869779363/3906250000000000:ℚ) (1502850548261,1506945941321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (56383279821786771/125000000000000000:ℚ) (3130653231679,3135878234795), powerIntervalFromScaled (9813760078026827/15625000000000000:ℚ) (5074133962213,5079079423431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890)⟩,⟨powerIntervalFromScaled (43295055129886771/125000000000000000:ℚ) (2129622988350,2134357804337), powerIntervalFromScaled (17228382014800529/31250000000000000:ℚ) (4195348880442,4200584786339)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824)⟩,⟨powerIntervalFromScaled (28888578050318207/200000000000000000:ℚ) (594614776434,597029500248), powerIntervalFromScaled (233052280387316351/1000000000000000000:ℚ) (1194797612668,1198448215732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343)⟩,⟨powerIntervalFromScaled (107245727879938207/200000000000000000:ℚ) (4029012658141,4034275316973), powerIntervalFromScaled (613293162924516351/1000000000000000000:ℚ) (4900813543286,4905834897428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227)⟩,⟨powerIntervalFromScaled (83234667582258207/200000000000000000:ℚ) (2783744782266,2788861076785), powerIntervalFromScaled (508461440815016351/1000000000000000000:ℚ) (3728327017252,3733612720315)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458)⟩,⟨powerIntervalFromScaled (82991720946570491/500000000000000000:ℚ) (728276522979,731021173227), powerIntervalFromScaled (207893776395127123/1000000000000000000:ℚ) (1011404169772,1014737203747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238)⟩,⟨powerIntervalFromScaled (281999775107570491/500000000000000000:ℚ) (4336970265640,4342175915030), powerIntervalFromScaled (600684455895827123/1000000000000000000:ℚ) (4754534928292,4759613499755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586)⟩,⟨powerIntervalFromScaled (217962411040170491/500000000000000000:ℚ) (2978544380919,2983728901541), powerIntervalFromScaled (480442424324027123/1000000000000000000:ℚ) (3432458314687,3437732683142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406)⟩,⟨powerIntervalFromScaled (10122206730457877/62500000000000000:ℚ) (702639283002,705323608782), powerIntervalFromScaled (201692545498585881/1000000000000000000:ℚ) (967698873936,970949464619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (600782508239185881/1000000000000000000:ℚ) (4755667084914,4760745238083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (26868225655964127/62500000000000000:ℚ) (2918602908669,2923768442310), powerIntervalFromScaled (472486565129885881/1000000000000000000:ℚ) (3349861357116,3355126151539)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266)⟩,⟨powerIntervalFromScaled (155366355720931759/1000000000000000000:ℚ) (661332420197,663916696234), powerIntervalFromScaled (38595317708255327/200000000000000000:ℚ) (907307398850,910439367875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188)⟩,⟨powerIntervalFromScaled (565888049228731759/1000000000000000000:ℚ) (4358169895450,4363370439010), powerIntervalFromScaled (119676370773955327/200000000000000000:ℚ) (4727972431531,4733060705707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217)⟩,⟨powerIntervalFromScaled (421080499725831759/1000000000000000000:ℚ) (2831754218294,2836889094739), powerIntervalFromScaled (92359634786235327/200000000000000000:ℚ) (3239897026534,3245144522750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353)⟩,⟨powerIntervalFromScaled (36565832586218289/250000000000000000:ℚ) (605577975253,608021269724), powerIntervalFromScaled (181800592723329659/1000000000000000000:ℚ) (831687375000,834662601360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942)⟩,⟨powerIntervalFromScaled (140764981646493289/250000000000000000:ℚ) (4326434497295,4331642628882), powerIntervalFromScaled (593537007512229659/1000000000000000000:ℚ) (4672236055006,4677343990739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932)⟩,⟨powerIntervalFromScaled (102384295421743289/250000000000000000:ℚ) (2719231886606,2724321334777), powerIntervalFromScaled (448430795760829659/1000000000000000000:ℚ) (3104006995289,3109225688581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9634968627083,9636604776944)⟩,⟨powerIntervalFromScaled (13469814190295459/100000000000000000:ℚ) (537014725009,539274427299), powerIntervalFromScaled (168226125100875853/1000000000000000000:ℚ) (742674803479,745452760284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405)⟩,⟨powerIntervalFromScaled (55778417185685459/100000000000000000:ℚ) (4267428679831,4272650029680), powerIntervalFromScaled (586309367868075853/1000000000000000000:ℚ) (4589474860695,4594610227051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076)⟩,⟨powerIntervalFromScaled (39531253268975459/100000000000000000:ℚ) (2582563105052,2587588350582), powerIntervalFromScaled (432444875610375853/1000000000000000000:ℚ) (2943923459769,2949097227549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9634968627083,9636604776944), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485)⟩,⟨powerIntervalFromScaled (120729314114392109/1000000000000000000:ℚ) (457747429053,459779010458), powerIntervalFromScaled (152323904227074121/1000000000000000000:ℚ) (642526474787,645063983856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444)⟩,⟨powerIntervalFromScaled (550119156518492109/1000000000000000000:ℚ) (4182156112056,4187394490557), powerIntervalFromScaled (576769489104274121/1000000000000000000:ℚ) (4480952042263,4486120125059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829)⟩,⟨powerIntervalFromScaled (378464060179992109/1000000000000000000:ℚ) (2423583388928,2428520832483), powerIntervalFromScaled (413910029360274121/1000000000000000000:ℚ) (2761688771208,2766796131508)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10353547810018,10355198057277)⟩,⟨powerIntervalFromScaled (2501611355939927/31250000000000000:ℚ) (251378685052,252711754357), powerIntervalFromScaled (137897664148612827/1000000000000000000:ℚ) (555722837381,558033821318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007)⟩,⟨powerIntervalFromScaled (16320518753658677/31250000000000000:ℚ) (3876795557875,3882074067119), powerIntervalFromScaled (568720944706312827/1000000000000000000:ℚ) (4390031873113,4395224464646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076)⟩,⟨powerIntervalFromScaled (2590058689923263/7812500000000000:ℚ) (1997903122556,2002528664704), powerIntervalFromScaled (396628907101712827/1000000000000000000:ℚ) (2595117384318,2600148952699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10353547810018,10355198057277), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (39909613833045347/1000000000000000000:ℚ) (91068874333,91685390696), powerIntervalFromScaled (46167609499212769/500000000000000000:ℚ) (309574561151,311123201354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (267897151482062769/500000000000000000:ℚ) (4024253119963,4029516401112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (284308825479445347/1000000000000000000:ℚ) (1596744584425,1600956523463), powerIntervalFromScaled (172260328204312769/500000000000000000:ℚ) (2113142042774,2117863842453)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (603820433509/10000000000000:ℚ) (166606216766,167588688831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680)⟩,⟨powerIntervalFromScaled (105218324883/250000000000:ℚ) (2829721851041,2834855964704), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755)⟩,⟨powerIntervalFromScaled (334413792249/2000000000000:ℚ) (736120250826,738883095723), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (4531506516031759/1000000000000000000:ℚ) (3811751144,3855083193), powerIntervalFromScaled (156569670815474121/1000000000000000000:ℚ) (668817260524,671419934595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (351070715088825879/1000000000000000000:ℚ) (2172000988117,2176768435174), powerIntervalFromScaled (476913429683868241/1000000000000000000:ℚ) (3395742573562,3401013042734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (50195382036025879/1000000000000000000:ℚ) (127244191809,128044092551), powerIntervalFromScaled (222300526666568241/1000000000000000000:ℚ) (1115249172793,1118767399925)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009)⟩,⟨powerIntervalFromScaled (38790897260620491/500000000000000000:ℚ) (240145987780,241435337188), powerIntervalFromScaled (170228576738985881/1000000000000000000:ℚ) (755605426319,758412951998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801)⟩,⟨powerIntervalFromScaled (350707838181814119/1000000000000000000:ℚ) (2168726884782,2173491853431), powerIntervalFromScaled (214691710714629509/500000000000000000:ℚ) (2913571446722,2918735306660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943)⟩,⟨powerIntervalFromScaled (24629931467614119/1000000000000000000:ℚ) (45040405056,45391184451), powerIntervalFromScaled (64037362312029509/500000000000000000:ℚ) (498933869136,501086250244)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062)⟩,⟨powerIntervalFromScaled (112576603362133409/1000000000000000000:ℚ) (413363960373,415259367735), powerIntervalFromScaled (164555778712716351/1000000000000000000:ℚ) (719157065820,721880409233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8523034975673,8529256827114)⟩,⟨powerIntervalFromScaled (363054268482083649/1000000000000000000:ℚ) (2280991322209,2285837288563), powerIntervalFromScaled (407203641445066591/1000000000000000000:ℚ) (2696659873130,2701739411614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11910295311063,11919850219760)⟩,⟨powerIntervalFromScaled (23994929217483649/1000000000000000000:ℚ) (43356579388,43696635573), powerIntervalFromScaled (81192212040666591/1000000000000000000:ℚ) (256620655119,257973877580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500)⟩,⟨powerIntervalFromScaled (23579646229038207/200000000000000000:ℚ) (442173999533,444158538134), powerIntervalFromScaled (172842225218257037/1000000000000000000:ℚ) (772587975841,775433853111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8523034975673,8529256827114), powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731)⟩,⟨powerIntervalFromScaled (361458439258642963/1000000000000000000:ℚ) (2266380632428,2271216515270), powerIntervalFromScaled (81660539039741793/200000000000000000:ℚ) (2707283497660,2712367733857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11910295311063,11919850219760), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807)⟩,⟨powerIntervalFromScaled (9163188151042963/1000000000000000000:ℚ) (10646469073,10751629182), powerIntervalFromScaled (13915332331941793/200000000000000000:ℚ) (204872459522,206019413973)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563)⟩,⟨powerIntervalFromScaled (67066054112645613/500000000000000000:ℚ) (533726069468,535976661008), powerIntervalFromScaled (5141163718788029/31250000000000000:ℚ) (718911387763,721634154877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8856827127692,8861738022260)⟩,⟨powerIntervalFromScaled (5830235659829423/15625000000000000:ℚ) (2373965365158,2378872382049), powerIntervalFromScaled (199249036544904387/500000000000000000:ℚ) (2612976498263,2618016910986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12439365180173,12451826815250)⟩,⟨powerIntervalFromScaled (55180480195637/3906250000000000:ℚ) (20017657658,20197062026), powerIntervalFromScaled (23407206768004387/500000000000000000:ℚ) (114937558226,115676989769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872)⟩,⟨powerIntervalFromScaled (33896254362121751/250000000000000000:ℚ) (542180226206,544454180300), powerIntervalFromScaled (166800131168456399/1000000000000000000:ℚ) (733509495072,736266297367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8856827127692,8861738022260), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8969640949345,8974095725465)⟩,⟨powerIntervalFromScaled (374208067772243601/1000000000000000000:ℚ) (2383929944831,2388843190765), powerIntervalFromScaled (100065739821628249/250000000000000000:ℚ) (2629874571471,2634923191124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12439365180173,12451826815250), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665)⟩,⟨powerIntervalFromScaled (8421650552243601/1000000000000000000:ℚ) (9413357746,9508018323), powerIntervalFromScaled (10502288509603249/250000000000000000:ℚ) (98140966052,98794748756)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549)⟩,⟨powerIntervalFromScaled (136515356111145551/1000000000000000000:ℚ) (547615554384,549904428247), powerIntervalFromScaled (10535235610842401/62500000000000000:ℚ) (744850185736,747633139575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8969640949345,8974095725465), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9083231079838,9087220079487)⟩,⟨powerIntervalFromScaled (23487782477045099/62500000000000000:ℚ) (2398780107629,2403702525699), powerIntervalFromScaled (402552503174454449/1000000000000000000:ℚ) (2651846999274,2656906057201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12799002646398,12813499682839)⟩,⟨powerIntervalFromScaled (198534956095099/62500000000000000:ℚ) (2270208090,2297724991), powerIntervalFromScaled (37667558373454449/1000000000000000000:ℚ) (83703099244,84279957043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029)⟩,⟨powerIntervalFromScaled (27383817064647449/200000000000000000:ℚ) (549979564850,552274903547), powerIntervalFromScaled (169803736277974511/1000000000000000000:ℚ) (752856201092,755657466872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9083231079838,9087220079487), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710)⟩,⟨powerIntervalFromScaled (377928848253925489/1000000000000000000:ℚ) (2418585474580,2423519919929), powerIntervalFromScaled (81074145041312551/200000000000000000:ℚ) (2678971870009,2684043453444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12799002646398,12813499682839), powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6758713710112551/200000000000000000:ℚ) (71447541817,71956293307)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084)⟩,⟨powerIntervalFromScaled (136792288846499567/1000000000000000000:ℚ) (549236771330,551530080297), powerIntervalFromScaled (85257874851465701/500000000000000000:ℚ) (757465562464,760277315447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9312743655553,9315771909796)⟩,⟨powerIntervalFromScaled (190292663312934299/500000000000000000:ℚ) (2443424068877,2448373268904), powerIntervalFromScaled (408721523326900433/1000000000000000000:ℚ) (2711335410570,2716421422713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30391004548500433/1000000000000000000:ℚ) (61200722458,61650212606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847)⟩,⟨powerIntervalFromScaled (68065582607349461/500000000000000000:ℚ) (545368925148,547651641562), powerIntervalFromScaled (170695657518619179/1000000000000000000:ℚ) (758631631099,761446030709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9312743655553,9315771909796), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728)⟩,⟨powerIntervalFromScaled (383778099393280821/1000000000000000000:ℚ) (2473382496298,2478349009975), powerIntervalFromScaled (206304340424150539/500000000000000000:ℚ) (2749032098035,2754134217365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13731786093350539/500000000000000000:ℚ) (52794723909,53193760032)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830)⟩,⟨powerIntervalFromScaled (16866502576493633/125000000000000000:ℚ) (538375413676,540638877068), powerIntervalFromScaled (42584856859089257/250000000000000000:ℚ) (756323280952,759132438791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9545371592227,9547399815847)⟩,⟨powerIntervalFromScaled (96877797765485743/250000000000000000:ℚ) (2508556072199,2513542248556), powerIntervalFromScaled (52129484196568867/125000000000000000:ℚ) (2792164725540,2797284364405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3126858779881367/125000000000000000:ℚ) (46070912211,46428209152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (16648907801449271/125000000000000000:ℚ) (528273833925,530509256453), powerIntervalFromScaled (169443139987104423/1000000000000000000:ℚ) (750525186411,753321133227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9545371592227,9547399815847), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (391788513418895577/1000000000000000000:ℚ) (2549048897813,2554056833600), powerIntervalFromScaled (52750834531150729/125000000000000000:ℚ) (2840844425254,2845982687783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2881049610913229/125000000000000000:ℚ) (40884480802,41208621441)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540)⟩,⟨powerIntervalFromScaled (65452696647813357/500000000000000000:ℚ) (515100760559,517299197401), powerIntervalFromScaled (168002981786402759/1000000000000000000:ℚ) (741238230886,744012882738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9781121565699,9782110042017)⟩,⟨powerIntervalFromScaled (396613872265897241/1000000000000000000:ℚ) (2594973888850,2600005385455), powerIntervalFromScaled (213762284227286643/500000000000000000:ℚ) (2895190651503,2900348290874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10783777796836643/500000000000000000:ℚ) (37109869268,37409287036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540), powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389)⟩,⟨powerIntervalFromScaled (128071005887704321/1000000000000000000:ℚ) (498912737035,501065057454), powerIntervalFromScaled (166015239402756673/1000000000000000000:ℚ) (728480046383,731225170264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9781121565699,9782110042017), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868)⟩,⟨powerIntervalFromScaled (401990973549343327/1000000000000000000:ℚ) (2646452759734,2651509279367), powerIntervalFromScaled (433592939956695679/1000000000000000000:ℚ) (2955331127218,2960508502349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20575660460595679/1000000000000000000:ℚ) (34646778537,34929767538)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343)⟩,⟨powerIntervalFromScaled (105522532950295661/1000000000000000000:ℚ) (376130387864,377906285121), powerIntervalFromScaled (178879894617933969/1000000000000000000:ℚ) (812268940516,815202354776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182)⟩,⟨powerIntervalFromScaled (395852826498166031/1000000000000000000:ℚ) (2587713577424,2592741427526), powerIntervalFromScaled (459377340516604339/1000000000000000000:ℚ) (3215151793408,3220394664572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41180085828933969/1000000000000000000:ℚ) (95328483018,95967536546)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758)⟩,⟨powerIntervalFromScaled (95801432273356299/1000000000000000000:ℚ) (326671654781,328280481922), powerIntervalFromScaled (17229758442913311/100000000000000000:ℚ) (769039313177,771877221323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620)⟩,⟨powerIntervalFromScaled (40912875478466689/100000000000000000:ℚ) (2715276959295,2720364690665), powerIntervalFromScaled (475640712701443701/1000000000000000000:ℚ) (3382531696783,3387800623785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4282854368603311/100000000000000000:ℚ) (100945749108,101614104784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002)⟩,⟨powerIntervalFromScaled (41911340856508537/500000000000000000:ℚ) (268838029061,270237628360), powerIntervalFromScaled (16346944976085211/100000000000000000:ℚ) (712242200380,714949276959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172)⟩,⟨powerIntervalFromScaled (42466287642214789/100000000000000000:ℚ) (2866965157901,2872112918284), powerIntervalFromScaled (247109369009741463/500000000000000000:ℚ) (3576968981672,3582253275139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327), powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22397882580091463/500000000000000000:ℚ) (107780034094,108483434112)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301)⟩,⟨powerIntervalFromScaled (21511581371774001/1000000000000000000:ℚ) (36969462359,37267950122), powerIntervalFromScaled (184403682740097333/1000000000000000000:ℚ) (849115267601,852127463977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219)⟩,⟨powerIntervalFromScaled (417177338368102667/1000000000000000000:ℚ) (2793546446703,2798666630893), powerIntervalFromScaled (563140665675025999/1000000000000000000:ℚ) (4327339488310,4332547408129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (98675371275125999/1000000000000000000:ℚ) (341064599785,342723091695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38986737908730251/250000000000000000:ℚ) (664940525957,667533685999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083)⟩,⟨powerIntervalFromScaled (114782774890744749/250000000000000000:ℚ) (3212638116698,3217880502770), powerIntervalFromScaled (308582901900089943/500000000000000000:ℚ) (4946020546580,4951022941357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60928645529489943/500000000000000000:ℚ) (463999330479,466049580912)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118118434609101391/1000000000000000000:ℚ) (443379220356,445367427431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640)⟩,⟨powerIntervalFromScaled (510504252674498609/1000000000000000000:ℚ) (3750197314673,3755482483235), powerIntervalFromScaled (42543817423589317/62500000000000000:ℚ) (5705989289483,5710588155197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9595865473995567/62500000000000000:ℚ) (649984914738,652541065127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129343307892506819/1000000000000000000:ℚ) (506159119777,508332175753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098)⟩,⟨powerIntervalFromScaled (285735140470860141/500000000000000000:ℚ) (4421023743067,4426208281216), powerIntervalFromScaled (753898105218406819/1000000000000000000:ℚ) (6622684281081,6626604202926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193851865076306819/1000000000000000000:ℚ) (913316602584,916460627947)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19895489613767337/100000000000000000:ℚ) (948598522352,951812198791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479)⟩,⟨powerIntervalFromScaled (160547765222342689/250000000000000000:ℚ) (5241273836574,5246138058497), powerIntervalFromScaled (83689899294527337/100000000000000000:ℚ) (7712620548154,7715497475802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936)⟩,⟨powerIntervalFromScaled (2251285060917689/250000000000000000:ℚ) (10379665593,10482572369), powerIntervalFromScaled (24294876097237337/100000000000000000:ℚ) (1269523347916,1273291348713)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (139230515250312769/500000000000000000:ℚ) (1549063455851,1553217233053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (464918779567762769/500000000000000000:ℚ) (8993213873940,8994584291116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (150476876896362769/500000000000000000:ℚ) (1734920078448,1739289212221)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T35Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T35Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T35Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T35Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T35Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T35Pack4Fast.wy smallRowParametersB8T35Pack4Fast.wz smallRowParametersB8T35Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9017426273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7526738273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-65651/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9039755273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2600547273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-3609/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9170898273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4785794273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-168073/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T33Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T34Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T35Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
