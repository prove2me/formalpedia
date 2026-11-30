-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:10:44.430863+00:00
-- url     : https://prove2.me/submissions/72b3bf24-35dd-4ef8-9e54-0bb7cf831021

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

def smallRowParametersB3T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4953694273129/8000000000000:ℚ),(3926286273129/8000000000000:ℚ),(143891/500000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (557511660343,565083441491)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516), powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689)⟩,⟨powerIntervalFromScaled (90567166345930311/200000000000000000:ℚ) (3121839963611,3127270510961), powerIntervalFromScaled (43699730349245399/62500000000000000:ℚ) (5910720204884,5915362018785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753)⟩,⟨powerIntervalFromScaled (79576085664650311/200000000000000000:ℚ) (2581326788408,2586551146779), powerIntervalFromScaled (41616352599845399/62500000000000000:ℚ) (5501304524075,5506214866722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (557511660343,565083441491), powerIntervalFromScaled (1557/4000:ℚ) (1327667271244,1340253540756)⟩,⟨powerIntervalFromScaled (76524766184590311/200000000000000000:ℚ) (2437195305183,2442337444308), powerIntervalFromScaled (41217953683764149/62500000000000000:ℚ) (5424088783588,5429044774068)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689), powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067)⟩,⟨powerIntervalFromScaled (153265713463101073/250000000000000000:ℚ) (4872390558258,4877623503945), powerIntervalFromScaled (367750871614757383/500000000000000000:ℚ) (6367177380161,6371470020361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411)⟩,⟨powerIntervalFromScaled (137091405929501073/250000000000000000:ℚ) (4135880464841,4141335533076), powerIntervalFromScaled (340454655649257383/500000000000000000:ℚ) (5684960212153,5689755526607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1327667271244,1340253540756), powerIntervalFromScaled (3633/8000:ℚ) (1846525796560,1861159635900)⟩,⟨powerIntervalFromScaled (131794840317276073/250000000000000000:ℚ) (3903214665961,3908700713353), powerIntervalFromScaled (332864626749007383/500000000000000000:ℚ) (5499697304919,5504608614268)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067), powerIntervalFromScaled (2390217311/6424368000:ℚ) (1205310476011,1217286656636)⟩,⟨powerIntervalFromScaled (42179236953428707/62500000000000000:ℚ) (5610992498868,5615835222211), powerIntervalFromScaled (368620770500398657/500000000000000000:ℚ) (6389321974576,6393596404094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1895594835754,1910383409177)⟩,⟨powerIntervalFromScaled (37847382250047457/62500000000000000:ℚ) (4784995905884,4790264427989), powerIntervalFromScaled (336428652372248657/500000000000000000:ℚ) (5586446375704,5591304511087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1846525796560,1861159635900), powerIntervalFromScaled (1557/3200:ℚ) (2140309983641,2155784231497)⟩,⟨powerIntervalFromScaled (36313627110547457/62500000000000000:ℚ) (4502777736882,4508144648536), powerIntervalFromScaled (325872404986698657/500000000000000000:ℚ) (5330771424136,5335780390233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/6424368000:ℚ) (1205310476011,1217286656636), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (689097299303977249/1000000000000000000:ℚ) (5785700153811,5790428594024), powerIntervalFromScaled (751308883334212221/1000000000000000000:ℚ) (6569273773329,6573396008043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1895594835754,1910383409177), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (615358562929877249/1000000000000000000:ℚ) (4899225460201,4904447010605), powerIntervalFromScaled (682280447359912221/1000000000000000000:ℚ) (5701790386356,5706574712472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2140309983641,2155784231497), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (587202158480377249/1000000000000000000:ℚ) (4573379504231,4578724215401), powerIntervalFromScaled (657808932571212221/1000000000000000000:ℚ) (5403816536400,5408784240400)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437)⟩,⟨powerIntervalFromScaled (27945369769153313/40000000000000000:ℚ) (5903747056333,5908393806590), powerIntervalFromScaled (380351606803762207/500000000000000000:ℚ) (6690333439783,6694349137967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930)⟩,⟨powerIntervalFromScaled (24826278375181313/40000000000000000:ℚ) (4961338665034,4966533000004), powerIntervalFromScaled (343605137912962207/500000000000000000:ℚ) (5762433281022,5767177400579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (8823/16000:ℚ) (2797706002700,2814408357018)⟩,⟨powerIntervalFromScaled (23544780690829313/40000000000000000:ℚ) (4589610308237,4594949684805), powerIntervalFromScaled (329557208191712207/500000000000000000:ℚ) (5419583180341,5424541783992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306)⟩,⟨powerIntervalFromScaled (703475091725403277/1000000000000000000:ℚ) (5963957103176,5968560826710), powerIntervalFromScaled (765420139329089741/1000000000000000000:ℚ) (6751383666504,6755344395340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342)⟩,⟨powerIntervalFromScaled (621456166321803277/1000000000000000000:ℚ) (4970729462002,4975919580970), powerIntervalFromScaled (687650067708889741/1000000000000000000:ℚ) (5767853208048,5772593687665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2797706002700,2814408357018), powerIntervalFromScaled (4671/8000:ℚ) (3161728280349,3178786390856)⟩,⟨powerIntervalFromScaled (585270875470403277/1000000000000000000:ℚ) (4551293119789,4556644951979), powerIntervalFromScaled (655662129352889741/1000000000000000000:ℚ) (5377921008419,5382903510018)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2131129196234,2146580186496)⟩,⟨powerIntervalFromScaled (359589386883390123/500000000000000000:ℚ) (6160615717899,6165072636401), powerIntervalFromScaled (751658210184756561/1000000000000000000:ℚ) (6573762704378,6577881047717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2969324907415,2986220947023)⟩,⟨powerIntervalFromScaled (317607348857040123/500000000000000000:ℚ) (5133280183373,5138393172252), powerIntervalFromScaled (669805260515156561/1000000000000000000:ℚ) (5549249610345,5554130793942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3161728280349,3178786390856), powerIntervalFromScaled (19203/32000:ℚ) (3352655126581,3369819900253)⟩,⟨powerIntervalFromScaled (298427401195540123/500000000000000000:ℚ) (4684278704051,4689585268480), powerIntervalFromScaled (633655225725056561/1000000000000000000:ℚ) (5114771894064,5119894057224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2131129196234,2146580186496), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377)⟩,⟨powerIntervalFromScaled (143613678682585359/200000000000000000:ℚ) (6146643469801,6151111131175), powerIntervalFromScaled (750515251098535819/1000000000000000000:ℚ) (6559079056957,6563210112291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2969324907415,2986220947023), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879)⟩,⟨powerIntervalFromScaled (126442104292545359/200000000000000000:ℚ) (5097644773818,5102775337613), powerIntervalFromScaled (666695679980435819/1000000000000000000:ℚ) (5511433373367,5516337607652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19203/32000:ℚ) (3352655126581,3369819900253), powerIntervalFromScaled (9861/16000:ℚ) (3549556463313,3566777999621)⟩,⟨powerIntervalFromScaled (118321715977705359/200000000000000000:ℚ) (4623899545597,4629227370984), powerIntervalFromScaled (628362658063835819/1000000000000000000:ℚ) (5052117606605,5057270082618)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377), powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649)⟩,⟨powerIntervalFromScaled (349533404309362803/500000000000000000:ℚ) (5909119309626,5913762257901), powerIntervalFromScaled (760819444813027763/1000000000000000000:ℚ) (6691835666787,6695850022314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805)⟩,⟨powerIntervalFromScaled (304788978751562803/500000000000000000:ℚ) (4831745176196,4836994961280), powerIntervalFromScaled (675084110383227763/1000000000000000000:ℚ) (5613635597194,5618476651419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3549556463313,3566777999621), powerIntervalFromScaled (519/800:ℚ) (3961371508202,3978549812602)⟩,⟨powerIntervalFromScaled (282144333211712803/500000000000000000:ℚ) (4313554448261,4318972638904), powerIntervalFromScaled (634499791219727763/1000000000000000000:ℚ) (5124792803655,5129910011984)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645)⟩,⟨powerIntervalFromScaled (344911499802428549/500000000000000000:ℚ) (5794655961119,5799378328853), powerIntervalFromScaled (1503016379358099/2000000000000000:ℚ) (6571834786066,6575954801244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628)⟩,⟨powerIntervalFromScaled (298457986803278549/500000000000000000:ℚ) (4684984202927,4690290512039), powerIntervalFromScaled (1324193307051299/2000000000000000:ℚ) (5455655381360,5460592907410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3961371508202,3978549812602), powerIntervalFromScaled (10899/16000:ℚ) (4397346351626,4414260990106)⟩,⟨powerIntervalFromScaled (273333411229378549/500000000000000000:ℚ) (4117066126430,4122524440995), powerIntervalFromScaled (1233607586116299/2000000000000000:ℚ) (4916143116041,4921357369655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645), powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787)⟩,⟨powerIntervalFromScaled (168973460420642389/250000000000000000:ℚ) (5623532840116,5628367627742), powerIntervalFromScaled (737532406322539759/1000000000000000000:ℚ) (6393026579267,6397297951101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917)⟩,⟨powerIntervalFromScaled (144946476667392389/250000000000000000:ℚ) (4488752997039,4494124122845), powerIntervalFromScaled (644656074588739759/1000000000000000000:ℚ) (5245788126121,5250843217011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4397346351626,4414260990106), powerIntervalFromScaled (5709/8000:ℚ) (4857646641741,4874063908235)⟩,⟨powerIntervalFromScaled (131075662584442389/250000000000000000:ℚ) (3871956190310,3877444848502), powerIntervalFromScaled (594378438593439759/1000000000000000000:ℚ) (4655746868205,4661063625055)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (735543565490034721/1000000000000000000:ℚ) (6367709416475,6372001620499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449)⟩,⟨powerIntervalFromScaled (513146668917110653/1000000000000000000:ℚ) (3751497541387,3756992710014), powerIntervalFromScaled (639418665891434721/1000000000000000000:ℚ) (5183280410789,5188368118448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4857646641741,4874063908235), powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961)⟩,⟨powerIntervalFromScaled (446365875165910653/1000000000000000000:ℚ) (3056515897959,3061929478517), powerIntervalFromScaled (583878126184634721/1000000000000000000:ℚ) (4535386686735,4540743548383)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (355684177657262769/500000000000000000:ℚ) (6062550369353,6067081682998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (304706295026112769/500000000000000000:ℚ) (4829819151397,4835069721805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (271252328326812769/500000000000000000:ℚ) (4071085879846,4076551586812)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4186984736637/10000000000000:ℚ) (2782212435486,2787531466297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (519/400:ℚ) (17414808000324,17460222123108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1545830530777/2500000000000:ℚ) (4934054830313,4939261263708)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087)⟩,⟨powerIntervalFromScaled (81546624976178549/500000000000000000:ℚ) (696125630195,698900611005), powerIntervalFromScaled (604473397067434721/1000000000000000000:ℚ) (4772405927485,4777679379407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969)⟩,⟨powerIntervalFromScaled (137977288824628549/500000000000000000:ℚ) (1507717741674,1511982494040), powerIntervalFromScaled (710527445255634721/1000000000000000000:ℚ) (6052022159191,6056561319838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17414808000324,17460222123108), powerIntervalFromScaled (5709/4000:ℚ) (21334629737287,21410662742627)⟩,⟨powerIntervalFromScaled (237096860750878549/500000000000000000:ℚ) (3340583809902,3346056545135), powerIntervalFromScaled (955329064621434721/1000000000000000000:ℚ) (9350506707170,9351444213701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (16001043608349313/40000000000000000:ℚ) (2601808457025,2607043507523), powerIntervalFromScaled (924372061342927763/1000000000000000000:ℚ) (8908661336391,8910198441237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607)⟩,⟨powerIntervalFromScaled (20211336599365313/40000000000000000:ℚ) (3667326848735,3672823150076), powerIntervalFromScaled (1018445555411727763/1000000000000000000:ℚ) (10271812366232,10272224254284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21334629737287,21410662742627), powerIntervalFromScaled (1557/1000:ℚ) (25678801181494,25792748942795)⟩,⟨powerIntervalFromScaled (29925733068049313/40000000000000000:ℚ) (6528640334060,6532797584646), powerIntervalFromScaled (1313350331830527763/1000000000000000000:ℚ) (14917588396278,14926511815290)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415)⟩,⟨powerIntervalFromScaled (45218945003884957/62500000000000000:ℚ) (6215126746021,6219541301520), powerIntervalFromScaled (1022976667776812221/1000000000000000000:ℚ) (10338936829329,10339452103261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545)⟩,⟨powerIntervalFromScaled (51049085449947457/62500000000000000:ℚ) (7427524189674,7430822658638), powerIntervalFromScaled (1109366670789812221/1000000000000000000:ℚ) (11644966712515,11647618549619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25678801181494,25792748942795), powerIntervalFromScaled (519/320:ℚ) (28011542100075,28147329181089)⟩,⟨powerIntervalFromScaled (69318535941741207/62500000000000000:ℚ) (11640806916727,11643451586638), powerIntervalFromScaled (1431192849044212221/1000000000000000000:ℚ) (16922101904327,16935416589190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415), powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938)⟩,⟨powerIntervalFromScaled (213644200660826073/250000000000000000:ℚ) (7937968343106,7940705515797), powerIntervalFromScaled (588363748758107383/500000000000000000:ℚ) (12697026456992,12701560370442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457)⟩,⟨powerIntervalFromScaled (235050970480851073/250000000000000000:ℚ) (9133773290105,9135008894383), powerIntervalFromScaled (627144949334057383/500000000000000000:ℚ) (13943707482937,13950640055979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28011542100075,28147329181089), powerIntervalFromScaled (6747/4000:ℚ) (30452154960547,30611776813949)⟩,⟨powerIntervalFromScaled (314767383716651073/250000000000000000:ℚ) (14021740300640,14028828727156), powerIntervalFromScaled (802146831008657383/500000000000000000:ℚ) (20008333092178,20029092417877)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27382764650185,27512571091165)⟩,⟨powerIntervalFromScaled (258563533274743119/250000000000000000:ℚ) (10506605740837,10507382102223), powerIntervalFromScaled (75694720880689149/62500000000000000:ℚ) (13245163948149,13250730918681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782)⟩,⟨powerIntervalFromScaled (277775078370893119/250000000000000000:ℚ) (11671678140404,11674376053424), powerIntervalFromScaled (80239481665795399/62500000000000000:ℚ) (14428221985040,14436132710378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30452154960547,30611776813949), powerIntervalFromScaled (27507/16000:ℚ) (31713086448045,31885390771834)⟩,⟨powerIntervalFromScaled (364437089340643119/250000000000000000:ℚ) (17384801594332,17399182095478), powerIntervalFromScaled (103024843884870399/62500000000000000:ℚ) (20820577169686,20843419315232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27382764650185,27512571091165), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347)⟩,⟨powerIntervalFromScaled (1102917534125305591/1000000000000000000:ℚ) (11545771732165,11548253267587), powerIntervalFromScaled (1286110754980109101/1000000000000000000:ℚ) (14465819069107,14473806726429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571)⟩,⟨powerIntervalFromScaled (1174948024644205591/1000000000000000000:ℚ) (12668863396094,12673345176151), powerIntervalFromScaled (1353690672302509101/1000000000000000000:ℚ) (15594703318795,15605067467674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31713086448045,31885390771834), powerIntervalFromScaled (14013/8000:ℚ) (33001191296755,33186696905391)⟩,⟨powerIntervalFromScaled (1535949713911305591/1000000000000000000:ℚ) (18770206573734,18787886812775), powerIntervalFromScaled (1733135122084509101/1000000000000000000:ℚ) (22409716349646,22436769258181)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901)⟩,⟨powerIntervalFromScaled (585874737475415411/500000000000000000:ℚ) (12618291234064,12622679634183), powerIntervalFromScaled (1361323567359408923/1000000000000000000:ℚ) (15723894851276,15734538951490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034)⟩,⟨powerIntervalFromScaled (619339596372615411/500000000000000000:ℚ) (13689814198027,13696244221312), powerIntervalFromScaled (1423475934272708923/1000000000000000000:ℚ) (16788390721089,16801400914436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33001191296755,33186696905391), powerIntervalFromScaled (5709/3200:ℚ) (34316535620974,34515767780778)⟩,⟨powerIntervalFromScaled (807171925866515411/500000000000000000:ℚ) (20192516996709,20213744358404), powerIntervalFromScaled (1818116490147108923/1000000000000000000:ℚ) (24040320870419,24071870073056)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901), powerIntervalFromScaled (21660060019/12848736000:ℚ) (30414620518169,30573868594309)⟩,⟨powerIntervalFromScaled (633769198332249953/500000000000000000:ℚ) (14160343832571,14167710691123), powerIntervalFromScaled (171681446480619063/125000000000000000:ℚ) (15929865638948,15940959351185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617)⟩,⟨powerIntervalFromScaled (664540550837099953/500000000000000000:ℚ) (15180491064660,15189968517413), powerIntervalFromScaled (179097567409469063/125000000000000000:ℚ) (16949653726414,16963031350343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34316535620974,34515767780778), powerIntervalFromScaled (57609/32000:ℚ) (34984442957150,35190737358955)⟩,⟨powerIntervalFromScaled (859859403659249953/500000000000000000:ℚ) (22155639110059,22182007117850), powerIntervalFromScaled (229392306038694063/125000000000000000:ℚ) (24371292943439,24403775405350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (21660060019/12848736000:ℚ) (30414620518169,30573868594309), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779)⟩,⟨powerIntervalFromScaled (260546247363090311/200000000000000000:ℚ) (14740944346746,14749499402866), powerIntervalFromScaled (1410546504579982341/1000000000000000000:ℚ) (16565120886663,16577626206207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755)⟩,⟨powerIntervalFromScaled (272294548200450311/200000000000000000:ℚ) (15726423088706,15737072683390), powerIntervalFromScaled (1466978785877582341/1000000000000000000:ℚ) (17546559766708,17561317252737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34984442957150,35190737358955), powerIntervalFromScaled (3633/2000:ℚ) (35659184478160,35872674817413)⟩,⟨powerIntervalFromScaled (351942696142710311/200000000000000000:ℚ) (22915770609289,22944200477698), powerIntervalFromScaled (1877133716243382341/1000000000000000000:ℚ) (25193975955732,25228807183696)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779), powerIntervalFromScaled (22076840893/12848736000:ℚ) (31674735102705,31846650133505)⟩,⟨powerIntervalFromScaled (66898167668189253/50000000000000000:ℚ) (15329581604114,15339376285128), powerIntervalFromScaled (723844763567903021/500000000000000000:ℚ) (17209070371519,17223043879946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046)⟩,⟨powerIntervalFromScaled (69691583730239253/50000000000000000:ℚ) (16277898421609,16289760893951), powerIntervalFromScaled (750575842444953021/500000000000000000:ℚ) (18149554515170,18165736839748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35659184478160,35872674817413), powerIntervalFromScaled (58647/32000:ℚ) (36340768156906,36561588910715)⟩,⟨powerIntervalFromScaled (89987662220724253/50000000000000000:ℚ) (23684889345247,23715443929916), powerIntervalFromScaled (959591702428403021/500000000000000000:ℚ) (26026388005679,26063636777346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (31674735102705,31846650133505), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093)⟩,⟨powerIntervalFromScaled (171654234605884407/125000000000000000:ℚ) (15926160990493,15937246580484), powerIntervalFromScaled (742439829605826631/500000000000000000:ℚ) (17861618858305,17877117001125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777)⟩,⟨powerIntervalFromScaled (178269611946146907/125000000000000000:ℚ) (16834805508006,16847921218442), powerIntervalFromScaled (767649053440026631/500000000000000000:ℚ) (18758523674294,18776175429919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36340768156906,36561588910715), powerIntervalFromScaled (29583/16000:ℚ) (37029201904593,37257488326456)⟩,⟨powerIntervalFromScaled (229979647783396907/125000000000000000:ℚ) (24462907836446,24495649824532), powerIntervalFromScaled (980643242023976631/500000000000000000:ℚ) (26868440134139,26908175068046)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32962021041589,33147121645878)⟩,⟨powerIntervalFromScaled (1408541960995029873/1000000000000000000:ℚ) (16530591066432,16543018705791), powerIntervalFromScaled (15221159468061551/10000000000000000:ℚ) (18522674177764,18539753263731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897)⟩,⟨powerIntervalFromScaled (1458447421676129873/1000000000000000000:ℚ) (17397035604540,17411444539027), powerIntervalFromScaled (15694169503080551/10000000000000000:ℚ) (19373355701048,19392521096750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37029201904593,37257488326456), powerIntervalFromScaled (11937/6400:ℚ) (37724493571749,37960381686360)⟩,⟨powerIntervalFromScaled (1879964402108429873/1000000000000000000:ℚ) (25249740993330,25284732903679), powerIntervalFromScaled (20034419508543551/10000000000000000:ℚ) (27720045739706,27762335295087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32962021041589,33147121645878), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212)⟩,⟨powerIntervalFromScaled (45121461929166283/31250000000000000:ℚ) (17142783372749,17156604057842), powerIntervalFromScaled (1559397461076139621/1000000000000000000:ℚ) (19192147044768,19210863245315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963)⟩,⟨powerIntervalFromScaled (23292223349550329/15625000000000000:ℚ) (17964482631271,17980224402169), powerIntervalFromScaled (1603507140351239621/1000000000000000000:ℚ) (19993941665413,20014664527314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37724493571749,37960381686360), powerIntervalFromScaled (15051/8000:ℚ) (38426650949217,38670277547354)⟩,⟨powerIntervalFromScaled (60004188585916283/31250000000000000:ℚ) (26045305996737,26082610180105), powerIntervalFromScaled (2045648828290339621/1000000000000000000:ℚ) (28581120461651,28626032938311)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721)⟩,⟨powerIntervalFromScaled (369816884061813689/250000000000000000:ℚ) (17762652252586,17777916835524), powerIntervalFromScaled (1596723297265288921/1000000000000000000:ℚ) (19869950891498,19890360240262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069)⟩,⟨powerIntervalFromScaled (380730144449338689/250000000000000000:ℚ) (18537043034468,18554156881489), powerIntervalFromScaled (1637567627800088921/1000000000000000000:ℚ) (20620175119499,20642498891447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38426650949217,38670277547354), powerIntervalFromScaled (60723/32000:ℚ) (39135681769119,39387184402607)⟩,⟨powerIntervalFromScaled (490086308254688689/250000000000000000:ℚ) (26849522185020,26889200824335), powerIntervalFromScaled (2087906164253888921/1000000000000000000:ℚ) (29451582071011,29499185609253)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721), powerIntervalFromScaled (46029195719/25697472000:ℚ) (34609438851328,34811760554797)⟩,⟨powerIntervalFromScaled (191261242335394247/125000000000000000:ℚ) (18665227839376,18682652527552), powerIntervalFromScaled (400069504430651091/250000000000000000:ℚ) (19934891179777,19955464587165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199)⟩,⟨powerIntervalFromScaled (196313481808156747/125000000000000000:ℚ) (19393118092747,19412332631186), powerIntervalFromScaled (409865467490701091/250000000000000000:ℚ) (20655182677257,20677596792475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39135681769119,39387184402607), powerIntervalFromScaled (24393/12800:ℚ) (39492777120447,39748269590015)⟩,⟨powerIntervalFromScaled (252000458430631747/125000000000000000:ℚ) (27975443510095,28018506903846), powerIntervalFromScaled (523482230311101091/250000000000000000:ℚ) (29576320801820,29624313162051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (46029195719/25697472000:ℚ) (34609438851328,34811760554797), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517)⟩,⟨powerIntervalFromScaled (96748304942616433/62500000000000000:ℚ) (18986189397408,19004398168079), powerIntervalFromScaled (404701123173578937/250000000000000000:ℚ) (20274436574393,20295872915211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745)⟩,⟨powerIntervalFromScaled (99171621607266433/62500000000000000:ℚ) (19688038175591,19707989655467), powerIntervalFromScaled (414077326754278937/250000000000000000:ℚ) (20967371269483,20990594958993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39492777120447,39748269590015), powerIntervalFromScaled (30621/16000:ℚ) (39851593705800,40111110682554)⟩,⟨powerIntervalFromScaled (127269169124610183/62500000000000000:ℚ) (28389806982909,28434133295529), powerIntervalFromScaled (528731237374503937/250000000000000000:ℚ) (30012484686177,30061842790488)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517), powerIntervalFromScaled (46445976593/25697472000:ℚ) (35280350865186,35489793513073)⟩,⟨powerIntervalFromScaled (782932258494541349/500000000000000000:ℚ) (19309045704374,19328051391033), powerIntervalFromScaled (1637341397380067079/1000000000000000000:ℚ) (20615995411304,20638308402718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486)⟩,⟨powerIntervalFromScaled (801487261032541349/500000000000000000:ℚ) (19984197923717,20004896106552), powerIntervalFromScaled (1673148596521367079/1000000000000000000:ℚ) (21280895228504,21304938968127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39851593705800,40111110682554), powerIntervalFromScaled (123003/64000:ℚ) (40212132475594,40475708724390)⟩,⟨powerIntervalFromScaled (1028309911539091349/500000000000000000:ℚ) (28806312686312,28851917587777), powerIntervalFromScaled (2135932918511767079/1000000000000000000:ℚ) (30450926461213,30501667024140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (46445976593/25697472000:ℚ) (35280350865186,35489793513073), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396)⟩,⟨powerIntervalFromScaled (791882379211918809/500000000000000000:ℚ) (19633786965172,19653602383039), powerIntervalFromScaled (1655888628068451681/1000000000000000000:ℚ) (20959557808935,20982761150957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837)⟩,⟨powerIntervalFromScaled (809596736729518809/500000000000000000:ℚ) (20281585203647,20303039804385), powerIntervalFromScaled (1689979617212551681/1000000000000000000:ℚ) (21595742143430,21620616361866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40212132475594,40475708724390), powerIntervalFromScaled (61761/32000:ℚ) (40574394376750,40842064755888)⟩,⟨powerIntervalFromScaled (1038471459732318809/500000000000000000:ℚ) (29224951231505,29271850370735), powerIntervalFromScaled (2156952718917651681/1000000000000000000:ℚ) (30891636618653,30943776334982)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396), powerIntervalFromScaled (46862757467/25697472000:ℚ) (35958100578014,36174798210194)⟩,⟨powerIntervalFromScaled (1601673510557349013/1000000000000000000:ℚ) (19960403524723,19981041470754), powerIntervalFromScaled (837223041159325553/500000000000000000:ℚ) (21305114023860,21329221399338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875)⟩,⟨powerIntervalFromScaled (1635402691080449013/1000000000000000000:ℚ) (20580188012458,20602408699530), powerIntervalFromScaled (853401124593375553/500000000000000000:ℚ) (21911899732953,21937614811829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40574394376750,40842064755888), powerIntervalFromScaled (124041/64000:ℚ) (40938380352716,41210179813647)⟩,⟨powerIntervalFromScaled (2097275897114549013/1000000000000000000:ℚ) (29645713341954,29693922346838), powerIntervalFromScaled (1088992121331975553/500000000000000000:ℚ) (31334605761806,31388161306576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (35958100578014,36174798210194), powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985)⟩,⟨powerIntervalFromScaled (323918136338009451/200000000000000000:ℚ) (20288885864198,20310359117090), powerIntervalFromScaled (423253414733660183/250000000000000000:ℚ) (21652654447130,21677679521736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367)⟩,⟨powerIntervalFromScaled (330320413464409451/200000000000000000:ℚ) (20879994474729,20902990870131), powerIntervalFromScaled (430904093468210183/250000000000000000:ℚ) (22229355842370,22255922116296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40938380352716,41210179813647), powerIntervalFromScaled (1557/800:ℚ) (41304091343500,41580054930526)⟩,⟨powerIntervalFromScaled (423523731832049451/200000000000000000:ℚ) (30068589850813,30118124328235), powerIntervalFromScaled (549756845747185183/250000000000000000:ℚ) (31779824603033,31834812631541)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985), powerIntervalFromScaled (47279538341/25697472000:ℚ) (36642695935452,36866783371134)⟩,⟨powerIntervalFromScaled (327503236245807409/200000000000000000:ℚ) (20619224597383,20641545917581), powerIntervalFromScaled (1711591257940923051/1000000000000000000:ℚ) (22002169600741,22028126022963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792)⟩,⟨powerIntervalFromScaled (333558299152967409/200000000000000000:ℚ) (21180992839631,21204774518995), powerIntervalFromScaled (1740421874006723051/1000000000000000000:ℚ) (22548098440714,22575526197337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41304091343500,41580054930526), powerIntervalFromScaled (125079/64000:ℚ) (41671528285694,41951691135676)⟩,⟨powerIntervalFromScaled (427594221976647409/200000000000000000:ℚ) (30493571698472,30544447234336), powerIntervalFromScaled (2220082034395123051/1000000000000000000:ℚ) (32227283961322,32283721109131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (36642695935452,36866783371134), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881)⟩,⟨powerIntervalFromScaled (413862479916756097/250000000000000000:ℚ) (20951410467200,20974592596905), powerIntervalFromScaled (1730178780558263109/1000000000000000000:ℚ) (22353650134231,22380551535364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371)⟩,⟨powerIntervalFromScaled (420992717788756097/250000000000000000:ℚ) (21483171478092,21507747970760), powerIntervalFromScaled (1757218633607263109/1000000000000000000:ℚ) (22868115617993,22896415098051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41671528285694,41951691135676), powerIntervalFromScaled (62799/32000:ℚ) (42040692112500,42325089454563)⟩,⟨powerIntervalFromScaled (539583288672806097/250000000000000000:ℚ) (30920649930142,30972882089399), powerIntervalFromScaled (2241148092626463109/1000000000000000000:ℚ) (32676974759918,32734877642866)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37334144821898,37565757654384)⟩,⟨powerIntervalFromScaled (334678361712141913/200000000000000000:ℚ) (21285434342329,21309490005511), powerIntervalFromScaled (1748776129180811177/1000000000000000000:ℚ) (22707086821411,22734946815553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088)⟩,⟨powerIntervalFromScaled (340028017876421913/200000000000000000:ℚ) (21786518880062,21811899669162), powerIntervalFromScaled (1774006537951211177/1000000000000000000:ℚ) (23189395582495,23218576979876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42040692112500,42325089454563), powerIntervalFromScaled (126117/64000:ℚ) (42411583753757,42700250909003)⟩,⟨powerIntervalFromScaled (435740940019361913/200000000000000000:ℚ) (31349815693542,31403420020216), powerIntervalFromScaled (2262225454642711177/1000000000000000000:ℚ) (33128888024050,33188273238255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37334144821898,37565757654384), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743)⟩,⟨powerIntervalFromScaled (33826835210218879/20000000000000000:ℚ) (21621287213988,21646229116395), powerIntervalFromScaled (353476641470648499/200000000000000000:ℚ) (23062470557203,23091302741250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719)⟩,⟨powerIntervalFromScaled (34325980949168879/20000000000000000:ℚ) (22091023651886,22117218174407), powerIntervalFromScaled (358157094710168499/200000000000000000:ℚ) (23511926658217,23542000120018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42411583753757,42700250909003), powerIntervalFromScaled (31659/16000:ℚ) (42784204135970,43077176517188)⟩,⟨powerIntervalFromScaled (43981713073936879/20000000000000000:ℚ) (31781060236657,31836052253874), powerIntervalFromScaled (456662803719548499/200000000000000000:ℚ) (33583014878721,33643899000594)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38032455061508,38271729653040)⟩,⟨powerIntervalFromScaled (1709299689142161289/1000000000000000000:ℚ) (21958960192793,21984801021964), powerIntervalFromScaled (1785999919748933171/1000000000000000000:ℚ) (23419792354603,23449610308246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850)⟩,⟨powerIntervalFromScaled (1732447643497461289/1000000000000000000:ℚ) (22396674513735,22423692160604), powerIntervalFromScaled (1807555328129933171/1000000000000000000:ℚ) (23835697282341,23866672908924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42784204135970,43077176517188), powerIntervalFromScaled (25431/12800:ℚ) (43158554182329,43455867293709)⟩,⟨powerIntervalFromScaled (2219475924151761289/1000000000000000000:ℚ) (32214374905559,32270770115575), powerIntervalFromScaled (2304413683815833171/1000000000000000000:ℚ) (34039346546547,34101746132801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38032455061508,38271729653040), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367)⟩,⟨powerIntervalFromScaled (53977047158852343/31250000000000000:ℚ) (22298444505763,22325196931044), powerIntervalFromScaled (902313086074257423/500000000000000000:ℚ) (23779043341743,23809860627467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909)⟩,⟨powerIntervalFromScaled (6830413190211621/3906250000000000:ℚ) (22703460297144,22731310413306), powerIntervalFromScaled (912157995301357423/500000000000000000:ℚ) (24160696002829,24192583847881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43158554182329,43455867293709), powerIntervalFromScaled (63837/32000:ℚ) (43534634812740,43836324249591)⟩,⟨powerIntervalFromScaled (4374756681963623/1953125000000000:ℚ) (32649751142288,32707565026517), powerIntervalFromScaled (1162762175385457423/500000000000000000:ℚ) (34497874345704,34561805933365)⟩⟩])

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367), powerIntervalFromScaled (96851371489/51394944000:ℚ) (38560695177503,38805806035739)⟩,⟨powerIntervalFromScaled (876929675867861679/500000000000000000:ℚ) (22803998674762,22832122960061), powerIntervalFromScaled (1805371685406703821/1000000000000000000:ℚ) (23793458528943,23824316084182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909), powerIntervalFromScaled (91359778249/48371712000:ℚ) (38746138076343,38993305972749)⟩,⟨powerIntervalFromScaled (886666781545961679/500000000000000000:ℚ) (23176489024695,23205634864137), powerIntervalFromScaled (1824121679107703821/1000000000000000000:ℚ) (24156920168455,24188797377549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43534634812740,43836324249591), powerIntervalFromScaled (255867/128000:ℚ) (43723324383544,44027215359768)⟩,⟨powerIntervalFromScaled (1134452135626361679/500000000000000000:ℚ) (33272498354490,33332356570607), powerIntervalFromScaled (2327512617809603821/1000000000000000000:ℚ) (34541160476293,34605237162783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (96851371489/51394944000:ℚ) (38560695177503,38805806035739), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862)⟩,⟨powerIntervalFromScaled (1762890091942400867/1000000000000000000:ℚ) (22976493931332,23005090159467), powerIntervalFromScaled (181464920684083939/100000000000000000:ℚ) (23973080493903,24004440927299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (38746138076343,38993305972749), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186)⟩,⟨powerIntervalFromScaled (1781434381826400867/1000000000000000000:ℚ) (23332001384059,23361576380124), powerIntervalFromScaled (183245468647323939/100000000000000000:ℚ) (24319014683298,24351349282915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (43723324383544,44027215359768), powerIntervalFromScaled (128193/64000:ℚ) (43912446943849,44218548392315)⟩,⟨powerIntervalFromScaled (2279153012546500867/1000000000000000000:ℚ) (33493254795585,33553841917623), powerIntervalFromScaled (233803325648613939/100000000000000000:ℚ) (34770490497408,34835337273063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862), powerIntervalFromScaled (97268152363/51394944000:ℚ) (38915003462683,39164048175640)⟩,⟨powerIntervalFromScaled (1771922775041080521/1000000000000000000:ℚ) (23149439844020,23178511197153), powerIntervalFromScaled (911964521191778937/500000000000000000:ℚ) (24153177063522,24185043729724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39081709970011,39332610917269)⟩,⟨powerIntervalFromScaled (1789532545349980521/1000000000000000000:ℚ) (23487793414109,23517799896844), powerIntervalFromScaled (920392658273228937/500000000000000000:ℚ) (24481407622011,24514202078683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43912446943849,44218548392315), powerIntervalFromScaled (51381/25600:ℚ) (44102002607732,44410323472618)⟩,⟨powerIntervalFromScaled (2289404027507680521/1000000000000000000:ℚ) (33714524724910,33775844638659), powerIntervalFromScaled (1174278286040678937/500000000000000000:ℚ) (35000361775627,35065982735163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (97268152363/51394944000:ℚ) (38915003462683,39164048175640), powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734)⟩,⟨powerIntervalFromScaled (55654918458472051/31250000000000000:ℚ) (23322835355780,23352385013794), powerIntervalFromScaled (458302795178546461/250000000000000000:ℚ) (24333747172007,24366123423526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39081709970011,39332610917269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855)⟩,⟨powerIntervalFromScaled (56175876293872051/31250000000000000:ℚ) (23643863755689,23674304049398), powerIntervalFromScaled (462278388981571461/250000000000000000:ℚ) (24644097596160,24677354370630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (44102002607732,44410323472618), powerIntervalFromScaled (16089/8000:ℚ) (44291991489065,44602540725845)⟩,⟨powerIntervalFromScaled (2245759087085943/976562500000000:ℚ) (33936307104619,33998363693263), powerIntervalFromScaled (589770638156321461/250000000000000000:ℚ) (35230773262757,35297172498444)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734), powerIntervalFromScaled (97684933237/51394944000:ℚ) (39271031434333,39524044520563)⟩,⟨powerIntervalFromScaled (1789993928531225961/1000000000000000000:ℚ) (23496679416193,23526710556691), powerIntervalFromScaled (1842495610576035229/1000000000000000000:ℚ) (24514789760137,24547678947342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39418817474385,39673482327609)⟩,⟨powerIntervalFromScaled (1805720857792525961/1000000000000000000:ℚ) (23800211056051,23831087479300), powerIntervalFromScaled (1857439391280635229/1000000000000000000:ℚ) (24807083223707,24840804770935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44291991489065,44602540725845), powerIntervalFromScaled (257943/128000:ℚ) (44482413701524,44795200276947)⟩,⟨powerIntervalFromScaled (2309912834652025961/1000000000000000000:ℚ) (34158600902397,34221398046514), powerIntervalFromScaled (2369611186214435229/1000000000000000000:ℚ) (35461723916119,35528905517783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (97684933237/51394944000:ℚ) (39271031434333,39524044520563), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304)⟩,⟨powerIntervalFromScaled (359806475675621667/200000000000000000:ℚ) (23670970981369,23701486779673), powerIntervalFromScaled (925891160387863351/500000000000000000:ℚ) (24696303775180,24729709246302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39418817474385,39673482327609), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002)⟩,⟨powerIntervalFromScaled (362762196476661667/200000000000000000:ℚ) (23956833968807,23988148834431), powerIntervalFromScaled (932881404672763351/500000000000000000:ℚ) (24970363128942,25004551898108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (44482413701524,44795200276947), powerIntervalFromScaled (129231/64000:ℚ) (44673269358584,44988302250658)⟩,⟨powerIntervalFromScaled (464034121019441667/200000000000000000:ℚ) (34381405091418,34444946668983), powerIntervalFromScaled (1190071230505563351/500000000000000000:ℚ) (35693212698489,35761180753514)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304), powerIntervalFromScaled (98101714111/51394944000:ℚ) (39628780048597,39885796120893)⟩,⟨powerIntervalFromScaled (1808072730026385571/1000000000000000000:ℚ) (23845709013875,23876712643032), powerIntervalFromScaled (1861071300182951373/1000000000000000000:ℚ) (24878288170825,24912213271957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39757461394635,40015921088317)⟩,⟨powerIntervalFromScaled (1821898403105785571/1000000000000000000:ℚ) (24113731153852,24145486768957), powerIntervalFromScaled (1874083796925351373/1000000000000000000:ℚ) (25133935942434,25168594376942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44673269358584,44988302250658), powerIntervalFromScaled (258981/128000:ℚ) (44864558573522,45181846771496)⟩,⟨powerIntervalFromScaled (2330430605732985571/1000000000000000000:ℚ) (34604718650275,34669008536665), powerIntervalFromScaled (2390676365243251373/1000000000000000000:ℚ) (35925238578054,35993997171378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (98101714111/51394944000:ℚ) (39628780048597,39885796120893), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026)⟩,⟨powerIntervalFromScaled (9085574866740527/5000000000000000:ℚ) (24020892482664,24052387113445), powerIntervalFromScaled (935181268864890703/500000000000000000:ℚ) (25060741907105,25095189982201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39757461394635,40015921088317), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643)⟩,⟨powerIntervalFromScaled (9149915539759527/5000000000000000:ℚ) (24270901277315,24303099943284), powerIntervalFromScaled (941201170445740703/500000000000000000:ℚ) (25297800300951,25332930838433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (44864558573522,45181846771496), powerIntervalFromScaled (519/256:ℚ) (45056281459417,45375833963764)⟩,⟨powerIntervalFromScaled (11703464129203027/5000000000000000:ℚ) (34828540562939,34893582630930), powerIntervalFromScaled (1200606443601790703/500000000000000000:ℚ) (36157800528350,36227353742472)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026), powerIntervalFromScaled (19703698997/10278988800:ℚ) (39988250258074,40249304023164)⟩,⟨powerIntervalFromScaled (228269887283948751/125000000000000000:ℚ) (24196520362985,24228509163884), powerIntervalFromScaled (46991400560248239/25000000000000000:ℚ) (25243663950314,25278638341189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40097642533118,40359928080884)⟩,⟨powerIntervalFromScaled (229758135621773751/125000000000000000:ℚ) (24428343011471,24460987023971), powerIntervalFromScaled (47267960704548239/25000000000000000:ℚ) (25461954847403,25497559919723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45056281459417,45375833963764), powerIntervalFromScaled (260019/128000:ℚ) (45248438129151,45570263951553)⟩,⟨powerIntervalFromScaled (293869656844986251/125000000000000000:ℚ) (35052869818688,35118667938459), powerIntervalFromScaled (60293800381220739/25000000000000000:ℚ) (36390897528203,36461249443179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (19703698997/10278988800:ℚ) (39988250258074,40249304023164), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526)⟩,⟨powerIntervalFromScaled (917602547390930787/500000000000000000:ℚ) (24372591636326,24405077773564), powerIntervalFromScaled (944475871639306517/500000000000000000:ℚ) (25427053272947,25462557319278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40097642533118,40359928080884), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752)⟩,⟨powerIntervalFromScaled (923072161143130787/500000000000000000:ℚ) (24586055034704,24619146683687), powerIntervalFromScaled (949516022900606517/500000000000000000:ℚ) (25626398230788,25662480264047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (45248438129151,45570263951553), powerIntervalFromScaled (130269/64000:ℚ) (45441028695410,45765136858739)⟩,⟨powerIntervalFromScaled (1180611940944780787/500000000000000000:ℚ) (35277705412066,35344263451203), powerIntervalFromScaled (1211146868899956517/500000000000000000:ℚ) (36624528561690,36695683255139)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526), powerIntervalFromScaled (98935275859/51394944000:ℚ) (40349443011851,40614569270097)⟩,⟨powerIntervalFromScaled (1844252952919501811/1000000000000000000:ℚ) (24549105290331,24582091927855), powerIntervalFromScaled (237281211181401357/125000000000000000:ℚ) (25610908853609,25646945892937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40439361689400,40705504183771)⟩,⟨powerIntervalFromScaled (1854220808062101811/1000000000000000000:ℚ) (24744036031432,24777577601144), powerIntervalFromScaled (238417897602326357/125000000000000000:ℚ) (25791129106110,25827690520648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45441028695410,45765136858739), powerIntervalFromScaled (261057/128000:ℚ) (45634053270684,45960452808985)⟩,⟨powerIntervalFromScaled (2371492696686101811/1000000000000000000:ℚ) (35503046342823,35570368166318), powerIntervalFromScaled (304104755417501357/125000000000000000:ℚ) (36858692618062,36930654165162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (98935275859/51394944000:ℚ) (40349443011851,40614569270097), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625)⟩,⟨powerIntervalFromScaled (1853302662780113659/1000000000000000000:ℚ) (24726060318722,24759550618211), powerIntervalFromScaled (1907549850103640497/1000000000000000000:ℚ) (25795229676966,25831803044692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40439361689400,40705504183771), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279)⟩,⟨powerIntervalFromScaled (1862294530535013659/1000000000000000000:ℚ) (24902284692047,24936278461031), powerIntervalFromScaled (1915651820369040497/1000000000000000000:ℚ) (25956146134346,25993189344748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (45634053270684,45960452808985), powerIntervalFromScaled (32697/16000:ℚ) (45827511967269,46156211925744)⟩,⟨powerIntervalFromScaled (2381763688663413659/1000000000000000000:ℚ) (35728891615864,35796981086118), powerIntervalFromScaled (2443384920415540497/1000000000000000000:ℚ) (37093388691721,37166161165212)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625), powerIntervalFromScaled (99352056733/51394944000:ℚ) (40712359255527,40981592900624)⟩,⟨powerIntervalFromScaled (11639713840714109/6250000000000000:ℚ) (24903455721244,24937452842104), powerIntervalFromScaled (1916852214471304643/1000000000000000000:ℚ) (25980014733658,26017127763048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40782619660271,41052650272426)⟩,⟨powerIntervalFromScaled (5844892118742367/3125000000000000:ℚ) (25060799712856,25095247953959), powerIntervalFromScaled (1923957951651504643/1000000000000000000:ℚ) (26121447982367,26158975397467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45827511967269,46156211925744), powerIntervalFromScaled (52419/25600:ℚ) (46021404897266,46352414332257)⟩,⟨powerIntervalFromScaled (14950230296202859/6250000000000000:ℚ) (35955240241199,36024101218023), powerIntervalFromScaled (2453934357634604643/1000000000000000000:ℚ) (37328615782148,37402203252334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (40712359255527,40981592900624), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374)⟩,⟨powerIntervalFromScaled (935703799163399891/500000000000000000:ℚ) (25081290503588,25115797602958), powerIntervalFromScaled (38523135436970547/20000000000000000:ℚ) (26165263020239,26202919042421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40782619660271,41052650272426), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176)⟩,⟨powerIntervalFromScaled (939216819400599891/500000000000000000:ℚ) (25219579796029,25254484776405), powerIntervalFromScaled (38645231238574547/20000000000000000:ℚ) (26287033322887,26325047345770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (46021404897266,46352414332257), powerIntervalFromScaled (131307/64000:ℚ) (46215732172584,46549060151555)⟩,⟨powerIntervalFromScaled (1201156081250349891/500000000000000000:ℚ) (36182091233892,36251727574512), powerIntervalFromScaled (49289726873332547/20000000000000000:ℚ) (37564372893859,37638779428607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374), powerIntervalFromScaled (99768837607/51394944000:ℚ) (41076999931240,41350375949922)⟩,⟨powerIntervalFromScaled (940231402237949349/500000000000000000:ℚ) (25259563677314,25294583910065), powerIntervalFromScaled (1935463511588315737/1000000000000000000:ℚ) (26350973539107,26389175883074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41127417239773,41401367219307)⟩,⟨powerIntervalFromScaled (943249500677649349/500000000000000000:ℚ) (25378623649533,25413987630647), powerIntervalFromScaled (1940562638526815737/1000000000000000000:ℚ) (26452900834405,26491403862414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46215732172584,46549060151555), powerIntervalFromScaled (263133/128000:ℚ) (46410493904937,46746149506460)⟩,⟨powerIntervalFromScaled (1206294811835699349/500000000000000000:ℚ) (36409443614009,36479859173064), powerIntervalFromScaled (2475040867242115737/1000000000000000000:ℚ) (37800659036358,37875888701099)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (41076999931240,41350375949922), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081)⟩,⟨powerIntervalFromScaled (1889519823273490817/1000000000000000000:ℚ) (25438274259801,25473810778536), powerIntervalFromScaled (972386211550678917/500000000000000000:ℚ) (26537145298433,26575897291040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41127417239773,41401367219307), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415)⟩,⟨powerIntervalFromScaled (1894561554126790817/1000000000000000000:ℚ) (25537929987075,25573755224712), powerIntervalFromScaled (974430584417378917/500000000000000000:ℚ) (26619049201153,26658043625890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (46410493904937,46746149506460), powerIntervalFromScaled (65913/32000:ℚ) (46605690205851,46943682519586)⟩,⟨powerIntervalFromScaled (2422869220643190817/1000000000000000000:ℚ) (36637296406564,36708495036111), powerIntervalFromScaled (1242798958575928917/500000000000000000:ℚ) (38037473224084,38113530081817)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081), powerIntervalFromScaled (100185618481/51394944000:ℚ) (41443365977700,41720919449436)⟩,⟨powerIntervalFromScaled (1898578645084002001/1000000000000000000:ℚ) (25617421274166,25653477229225), powerIntervalFromScaled (977041747928085753/500000000000000000:ℚ) (26723777312105,26763082278075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41473755219215,41751655893909)⟩,⟨powerIntervalFromScaled (1902621285640002001/1000000000000000000:ℚ) (25697497528052,25733786272320), powerIntervalFromScaled (978578570151735753/500000000000000000:ℚ) (26785477113030,26824965320363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46605690205851,46943682519586), powerIntervalFromScaled (264171/128000:ℚ) (46801321186656,47141659313337)⟩,⟨powerIntervalFromScaled (2433150943210002001/1000000000000000000:ℚ) (36865648641486,36937634191001), powerIntervalFromScaled (1248078741123135753/500000000000000000:ℚ) (38274814476361,38351702587649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (41443365977700,41720919449436), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341)⟩,⟨powerIntervalFromScaled (1907639260324421807/1000000000000000000:ℚ) (25797003749209,25833582288669), powerIntervalFromScaled (1963396719378127839/1000000000000000000:ℚ) (26910868599661,26950729861579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41473755219215,41751655893909), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016)⟩,⟨powerIntervalFromScaled (1910678184475921807/1000000000000000000:ℚ) (25857324997494,25894079492828), powerIntervalFromScaled (1965450540445627839/1000000000000000000:ℚ) (26952183265557,26992167635623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46801321186656,47141659313337), powerIntervalFromScaled (26469/12800:ℚ) (46997386958495,47340080009913)⟩,⟨powerIntervalFromScaled (2443434781220021807/1000000000000000000:ℚ) (37094499353553,37167275669933), powerIntervalFromScaled (2506719551435327839/1000000000000000000:ℚ) (38512681817356,38590405240333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341), powerIntervalFromScaled (20120479871/10278988800:ℚ) (41811458330208,42093224426917)⟩,⟨powerIntervalFromScaled (1916701659463150259/1000000000000000000:ℚ) (25977020719336,26014124989011), powerIntervalFromScaled (986356041624512801/500000000000000000:ℚ) (27098418186217,27138839064537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41821634387195,42103517162780)⟩,⟨powerIntervalFromScaled (1918732239271250259/1000000000000000000:ℚ) (26017411125999,26054633611169), powerIntervalFromScaled (986870678417662801/500000000000000000:ℚ) (27119166359823,27159649267031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46997386958495,47340080009913), powerIntervalFromScaled (265209/128000:ℚ) (47193887632321,47538944731305)⟩,⟨powerIntervalFromScaled (2453720724575250259/1000000000000000000:ℚ) (37323847582349,37397418509912), powerIntervalFromScaled (1258642056843912801/500000000000000000:ℚ) (38751074276032,38829637066401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (41811458330208,42093224426917), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (962882916510287231/500000000000000000:ℚ) (26157471224516,26195104367961), powerIntervalFromScaled (7928118308426501/4000000000000000:ℚ) (27286425102416,27327408915455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41821634387195,42103517162780), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (963391719359637231/500000000000000000:ℚ) (26177754649705,26215447357818), powerIntervalFromScaled (7928118308426501/4000000000000000:ℚ) (27286425102416,27327408915455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (47193887632321,47538944731305), powerIntervalFromScaled (519/250:ℚ) (47390823318895,47738253599300)⟩,⟨powerIntervalFromScaled (1232004381615937231/500000000000000000:ℚ) (37553692372233,37628061752725), powerIntervalFromScaled (10111404632121701/4000000000000000:ℚ) (38989990886092,39069397097122)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (557511660343,565083441491)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355)⟩,⟨powerIntervalFromScaled (64928509192610311/200000000000000000:ℚ) (1914336659526,1919067358579), powerIntervalFromScaled (38277921788257899/62500000000000000:ℚ) (4865196826430,4870432789456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753)⟩,⟨powerIntervalFromScaled (79576085664650311/200000000000000000:ℚ) (2581326788408,2586551146779), powerIntervalFromScaled (41616352599845399/62500000000000000:ℚ) (5501304524075,5506214866722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (557511660343,565083441491), powerIntervalFromScaled (1557/4000:ℚ) (1327667271244,1340253540756)⟩,⟨powerIntervalFromScaled (76524766184590311/200000000000000000:ℚ) (2437195305183,2442337444308), powerIntervalFromScaled (41217953683764149/62500000000000000:ℚ) (5424088783588,5429044774068)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854)⟩,⟨powerIntervalFromScaled (116604915093426073/250000000000000000:ℚ) (3260416042214,3265875875678), powerIntervalFromScaled (303985586199657383/500000000000000000:ℚ) (4813041440035,4818298802918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411)⟩,⟨powerIntervalFromScaled (137091405929501073/250000000000000000:ℚ) (4135880464841,4141335533076), powerIntervalFromScaled (340454655649257383/500000000000000000:ℚ) (5684960212153,5689755526607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1327667271244,1340253540756), powerIntervalFromScaled (3633/8000:ℚ) (1846525796560,1861159635900)⟩,⟨powerIntervalFromScaled (131794840317276073/250000000000000000:ℚ) (3903214665961,3908700713353), powerIntervalFromScaled (332864626749007383/500000000000000000:ℚ) (5499697304919,5504608614268)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2753995553281,2770640823230)⟩,⟨powerIntervalFromScaled (32470773412216207/62500000000000000:ℚ) (3820299502093,3825791647660), powerIntervalFromScaled (295568880231948657/500000000000000000:ℚ) (4618493099448,4623822771403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1895594835754,1910383409177)⟩,⟨powerIntervalFromScaled (37847382250047457/62500000000000000:ℚ) (4784995905884,4790264427989), powerIntervalFromScaled (336428652372248657/500000000000000000:ℚ) (5586446375704,5591304511087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1846525796560,1861159635900), powerIntervalFromScaled (1557/3200:ℚ) (2140309983641,2155784231497)⟩,⟨powerIntervalFromScaled (36313627110547457/62500000000000000:ℚ) (4502777736882,4508144648536), powerIntervalFromScaled (325872404986698657/500000000000000000:ℚ) (5330771424136,5335780390233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2753995553281,2770640823230), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (525443059448477249/1000000000000000000:ℚ) (3884338321384,3889825990272), powerIntervalFromScaled (596440375607212221/1000000000000000000:ℚ) (4679499937863,4684808227534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1895594835754,1910383409177), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (615358562929877249/1000000000000000000:ℚ) (4899225460201,4904447010605), powerIntervalFromScaled (682280447359912221/1000000000000000000:ℚ) (5701790386356,5706574712472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2140309983641,2155784231497), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (587202158480377249/1000000000000000000:ℚ) (4573379504231,4578724215401), powerIntervalFromScaled (657808932571212221/1000000000000000000:ℚ) (5403816536400,5408784240400)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907)⟩,⟨powerIntervalFromScaled (21081860459273313/40000000000000000:ℚ) (3901769346195,3907255522567), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930)⟩,⟨powerIntervalFromScaled (24826278375181313/40000000000000000:ℚ) (4961338665034,4966533000004), powerIntervalFromScaled (343605137912962207/500000000000000000:ℚ) (5762433281022,5767177400579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (8823/16000:ℚ) (2797706002700,2814408357018)⟩,⟨powerIntervalFromScaled (23544780690829313/40000000000000000:ℚ) (4589610308237,4594949684805), powerIntervalFromScaled (329557208191712207/500000000000000000:ℚ) (5419583180341,5424541783992)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3589485486327,3606712212844)⟩,⟨powerIntervalFromScaled (542478293271603277/1000000000000000000:ℚ) (4070795164675,4076260915924), powerIntervalFromScaled (7239301169386341/12500000000000000:ℚ) (4481453070542,4486826363962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2636402086471,2652877520658)⟩,⟨powerIntervalFromScaled (637861762490203277/1000000000000000000:ℚ) (5164745205959,5169842369748), powerIntervalFromScaled (8408206220143841/12500000000000000:ℚ) (5583996601233,5588856265962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2797706002700,2814408357018), powerIntervalFromScaled (3633/6400:ℚ) (2976753048770,2993656404078)⟩,⟨powerIntervalFromScaled (603783874148203277/1000000000000000000:ℚ) (4764408371396,4769684929159), powerIntervalFromScaled (8008356990693841/12500000000000000:ℚ) (5198175950912,5203255987599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3589485486327,3606712212844), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785)⟩,⟨powerIntervalFromScaled (539992573467246037/1000000000000000000:ℚ) (4043414371594,4048884154319), powerIntervalFromScaled (576484180990189741/1000000000000000000:ℚ) (4451239958869,4456622034608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2636402086471,2652877520658), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342)⟩,⟨powerIntervalFromScaled (637098729611546037/1000000000000000000:ℚ) (5155668916811,5160770674881), powerIntervalFromScaled (671792520975789741/1000000000000000000:ℚ) (5573460315420,5578326539460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/6400:ℚ) (2976753048770,2993656404078), powerIntervalFromScaled (4671/8000:ℚ) (3161728280349,3178786390856)⟩,⟨powerIntervalFromScaled (600913438760146037/1000000000000000000:ℚ) (4731161205114,4736450459230), powerIntervalFromScaled (637757424745889741/1000000000000000000:ℚ) (5163503805695,5168601599268)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3956821109034,3974001024382)⟩,⟨powerIntervalFromScaled (268218344989090123/500000000000000000:ℚ) (4004348268825,4009823323919), powerIntervalFromScaled (572751001392356561/1000000000000000000:ℚ) (4408946248869,4414340103915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2969324907415,2986220947023)⟩,⟨powerIntervalFromScaled (317607348857040123/500000000000000000:ℚ) (5133280183373,5138393172252), powerIntervalFromScaled (669805260515156561/1000000000000000000:ℚ) (5549249610345,5554130793942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3161728280349,3178786390856), powerIntervalFromScaled (19203/32000:ℚ) (3352655126581,3369819900253)⟩,⟨powerIntervalFromScaled (298427401195540123/500000000000000000:ℚ) (4684278704051,4689585268480), powerIntervalFromScaled (633655225725056561/1000000000000000000:ℚ) (5114771894064,5119894057224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3956821109034,3974001024382), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427)⟩,⟨powerIntervalFromScaled (106362396081585359/200000000000000000:ℚ) (3953721358201,3959202398699), powerIntervalFromScaled (567946059818535819/1000000000000000000:ℚ) (4354700661507,4360108737386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2969324907415,2986220947023), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879)⟩,⟨powerIntervalFromScaled (126442104292545359/200000000000000000:ℚ) (5097644773818,5102775337613), powerIntervalFromScaled (666695679980435819/1000000000000000000:ℚ) (5511433373367,5516337607652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19203/32000:ℚ) (3352655126581,3369819900253), powerIntervalFromScaled (9861/16000:ℚ) (3549556463313,3566777999621)⟩,⟨powerIntervalFromScaled (118321715977705359/200000000000000000:ℚ) (4623899545597,4629227370984), powerIntervalFromScaled (628362658063835819/1000000000000000000:ℚ) (5052117606605,5057270082618)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489)⟩,⟨powerIntervalFromScaled (253047076567362803/500000000000000000:ℚ) (3675976994334,3681473311126), powerIntervalFromScaled (574690209324627763/1000000000000000000:ℚ) (4430899704293,4436287520254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805)⟩,⟨powerIntervalFromScaled (304788978751562803/500000000000000000:ℚ) (4831745176196,4836994961280), powerIntervalFromScaled (675084110383227763/1000000000000000000:ℚ) (5613635597194,5618476651419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3549556463313,3566777999621), powerIntervalFromScaled (519/800:ℚ) (3961371508202,3978549812602)⟩,⟨powerIntervalFromScaled (282144333211712803/500000000000000000:ℚ) (4313554448261,4318972638904), powerIntervalFromScaled (634499791219727763/1000000000000000000:ℚ) (5124792803655,5129910011984)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616)⟩,⟨powerIntervalFromScaled (245278786003878549/500000000000000000:ℚ) (3511349133711,3516839858086), powerIntervalFromScaled (1117138860290699/2000000000000000:ℚ) (4249462957900,4254895734794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628)⟩,⟨powerIntervalFromScaled (298457986803278549/500000000000000000:ℚ) (4684984202927,4690290512039), powerIntervalFromScaled (1324193307051299/2000000000000000:ℚ) (5455655381360,5460592907410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3961371508202,3978549812602), powerIntervalFromScaled (10899/16000:ℚ) (4397346351626,4414260990106)⟩,⟨powerIntervalFromScaled (273333411229378549/500000000000000000:ℚ) (4117066126430,4122524440995), powerIntervalFromScaled (1233607586116299/2000000000000000:ℚ) (4916143116041,4921357369655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574)⟩,⟨powerIntervalFromScaled (117691723500967389/250000000000000000:ℚ) (3305168973193,3310636367308), powerIntervalFromScaled (538205683217339759/1000000000000000000:ℚ) (4023767862457,4029240367448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917)⟩,⟨powerIntervalFromScaled (144946476667392389/250000000000000000:ℚ) (4488752997039,4494124122845), powerIntervalFromScaled (644656074588739759/1000000000000000000:ℚ) (5245788126121,5250843217011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4397346351626,4414260990106), powerIntervalFromScaled (5709/8000:ℚ) (4857646641741,4874063908235)⟩,⟨powerIntervalFromScaled (131075662584442389/250000000000000000:ℚ) (3871956190310,3877444848502), powerIntervalFromScaled (594378438593439759/1000000000000000000:ℚ) (4655746868205,4661063625055)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (530258855119034721/1000000000000000000:ℚ) (3936765445147,3942248274551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449)⟩,⟨powerIntervalFromScaled (513146668917110653/1000000000000000000:ℚ) (3751497541387,3756992710014), powerIntervalFromScaled (639418665891434721/1000000000000000000:ℚ) (5183280410789,5188368118448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4857646641741,4874063908235), powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961)⟩,⟨powerIntervalFromScaled (446365875165910653/1000000000000000000:ℚ) (3056515897959,3061929478517), powerIntervalFromScaled (583878126184634721/1000000000000000000:ℚ) (4535386686735,4540743548383)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247744257793062769/500000000000000000:ℚ) (3563336823925,3568830534292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (304706295026112769/500000000000000000:ℚ) (4829819151397,4835069721805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (271252328326812769/500000000000000000:ℚ) (4071085879846,4076551586812)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1342323191681/2500000000000:ℚ) (4009752754462,4015227113949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4186984736637/10000000000000:ℚ) (2782212435486,2787531466297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (519/400:ℚ) (17414808000324,17460222123108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1545830530777/2500000000000:ℚ) (4934054830313,4939261263708)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652)⟩,⟨powerIntervalFromScaled (196686484949878549/500000000000000000:ℚ) (2538469165267,2543670362790), powerIntervalFromScaled (819838846723934721/1000000000000000000:ℚ) (7468363328349,7471618768925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969)⟩,⟨powerIntervalFromScaled (137977288824628549/500000000000000000:ℚ) (1507717741674,1511982494040), powerIntervalFromScaled (710527445255634721/1000000000000000000:ℚ) (6052022159191,6056561319838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17414808000324,17460222123108), powerIntervalFromScaled (5709/4000:ℚ) (21334629737287,21410662742627)⟩,⟨powerIntervalFromScaled (237096860750878549/500000000000000000:ℚ) (3340583809902,3346056545135), powerIntervalFromScaled (955329064621434721/1000000000000000000:ℚ) (9350506707170,9351444213701)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226)⟩,⟨powerIntervalFromScaled (338760638923490123/500000000000000000:ℚ) (5643441624363,5648263727748), powerIntervalFromScaled (922863153673627763/1000000000000000000:ℚ) (8887300092204,8888865369680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20783579044032,20855085865518)⟩,⟨powerIntervalFromScaled (284529927213990123/500000000000000000:ℚ) (4367255781695,4372660655413), powerIntervalFromScaled (819584024102827763/1000000000000000000:ℚ) (7464952436356,7468211483443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21334629737287,21410662742627), powerIntervalFromScaled (11937/8000:ℚ) (23453361122153,23547409839763)⟩,⟨powerIntervalFromScaled (405959883072540123/500000000000000000:ℚ) (7362596643455,7365962830332), powerIntervalFromScaled (1088816421527327763/1000000000000000000:ℚ) (11329824849339,11331940068068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679)⟩,⟨powerIntervalFromScaled (31818825973185313/40000000000000000:ℚ) (7144450573771,7148037983432), powerIntervalFromScaled (1060606604890789741/1000000000000000000:ℚ) (10901734519044,10903141895884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20783579044032,20855085865518), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607)⟩,⟨powerIntervalFromScaled (27721530295029313/40000000000000000:ℚ) (5834388383217,5839083561813), powerIntervalFromScaled (964422847483589741/1000000000000000000:ℚ) (9481593578291,9482347140155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23453361122153,23547409839763), powerIntervalFromScaled (1557/1000:ℚ) (25678801181494,25792748942795)⟩,⟨powerIntervalFromScaled (38400658607513313/40000000000000000:ℚ) (9418002771287,9418845905269), powerIntervalFromScaled (1259327623902389741/1000000000000000000:ℚ) (14025957833083,14033054701761)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738)⟩,⟨powerIntervalFromScaled (57008848193497457/62500000000000000:ℚ) (8735990066794,8737752699628), powerIntervalFromScaled (1197381606109112221/1000000000000000000:ℚ) (13025363852712,13030512411308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545)⟩,⟨powerIntervalFromScaled (51049085449947457/62500000000000000:ℚ) (7427524189674,7430822658638), powerIntervalFromScaled (1109366670789812221/1000000000000000000:ℚ) (11644966712515,11647618549619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25678801181494,25792748942795), powerIntervalFromScaled (519/320:ℚ) (28011542100075,28147329181089)⟩,⟨powerIntervalFromScaled (69318535941741207/62500000000000000:ℚ) (11640806916727,11643451586638), powerIntervalFromScaled (1431192849044212221/1000000000000000000:ℚ) (16922101904327,16935416589190)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774)⟩,⟨powerIntervalFromScaled (107031629101540681/100000000000000000:ℚ) (11048488129486,11050135374414), powerIntervalFromScaled (613730739899907383/500000000000000000:ℚ) (13508288752485,13514363786362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25892300047902,26008206177810)⟩,⟨powerIntervalFromScaled (98309288789540681/100000000000000000:ℚ) (9752541771903,9752906609396), powerIntervalFromScaled (571968299201707383/500000000000000000:ℚ) (12181270513817,12184864747814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28011542100075,28147329181089), powerIntervalFromScaled (26469/16000:ℚ) (29218329625519,29365781278251)⟩,⟨powerIntervalFromScaled (130195854083860681/100000000000000000:ℚ) (14728117059824,14736645489750), powerIntervalFromScaled (739847054223757383/500000000000000000:ℚ) (17770168460225,17785450752374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655)⟩,⟨powerIntervalFromScaled (282475818097551073/250000000000000000:ℚ) (11962636461788,11965842150041), powerIntervalFromScaled (1292672660639209283/1000000000000000000:ℚ) (14574243576225,14582453912720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25892300047902,26008206177810), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457)⟩,⟨powerIntervalFromScaled (261786332412326073/250000000000000000:ℚ) (10699315813330,10700397200897), powerIntervalFromScaled (1213909857419409283/1000000000000000000:ℚ) (13290027975056,13295681023298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29218329625519,29365781278251), powerIntervalFromScaled (6747/4000:ℚ) (30452154960547,30611776813949)⟩,⟨powerIntervalFromScaled (344937071852751073/250000000000000000:ℚ) (16037139345729,16048468808629), powerIntervalFromScaled (1563913620768609283/1000000000000000000:ℚ) (19273757447848,19292675635119)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351)⟩,⟨powerIntervalFromScaled (297281324809293119/250000000000000000:ℚ) (12893793545938,12898694299480), powerIntervalFromScaled (84847452763101649/62500000000000000:ℚ) (15660138900546,15670644645331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782)⟩,⟨powerIntervalFromScaled (277775078370893119/250000000000000000:ℚ) (11671678140404,11674376053424), powerIntervalFromScaled (80239481665795399/62500000000000000:ℚ) (14428221985040,14436132710378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30452154960547,30611776813949), powerIntervalFromScaled (27507/16000:ℚ) (31713086448045,31885390771834)⟩,⟨powerIntervalFromScaled (364437089340643119/250000000000000000:ℚ) (17384801594332,17399182095478), powerIntervalFromScaled (103024843884870399/62500000000000000:ℚ) (20820577169686,20843419315232)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682)⟩,⟨powerIntervalFromScaled (79514501471909343/62500000000000000:ℚ) (14237347683388,14244870109770), powerIntervalFromScaled (1366864817113609101/1000000000000000000:ℚ) (15817896378284,15828745175351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28670793432292,28812922826827)⟩,⟨powerIntervalFromScaled (74950534556971843/62500000000000000:ℚ) (13054535020196,13059738791339), powerIntervalFromScaled (1295757714228109101/1000000000000000000:ℚ) (14625307953920,14633623584151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31713086448045,31885390771834), powerIntervalFromScaled (55533/32000:ℚ) (32353738044904,32532577753926)⟩,⟨powerIntervalFromScaled (97513140136165593/62500000000000000:ℚ) (19206826471370,19225578965371), powerIntervalFromScaled (1667723206938009101/1000000000000000000:ℚ) (21179720315783,21203498661658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400)⟩,⟨powerIntervalFromScaled (1302142090835005591/1000000000000000000:ℚ) (14731163794477,14739698547136), powerIntervalFromScaled (1398463400064220163/1000000000000000000:ℚ) (16357328235992,16369367730183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28670793432292,28812922826827), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571)⟩,⟨powerIntervalFromScaled (1231720412336005591/1000000000000000000:ℚ) (13577116065212,13583325269638), powerIntervalFromScaled (1330045453481320163/1000000000000000000:ℚ) (15196655454664,15206167195635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55533/32000:ℚ) (32353738044904,32532577753926), powerIntervalFromScaled (14013/8000:ℚ) (33001191296755,33186696905391)⟩,⟨powerIntervalFromScaled (1600014873597205591/1000000000000000000:ℚ) (19930081553882,19950642799829), powerIntervalFromScaled (1709489903263320163/1000000000000000000:ℚ) (21962545806332,21988396222827)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230)⟩,⟨powerIntervalFromScaled (166494527864971709/125000000000000000:ℚ) (15228699800366,15238279590558), powerIntervalFromScaled (1429972598292308923/1000000000000000000:ℚ) (16900936110064,16914202489683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29824330672631,29977729560099)⟩,⟨powerIntervalFromScaled (158025482949121709/125000000000000000:ℚ) (14105718206050,14112975086788), powerIntervalFromScaled (1364312668079208923/1000000000000000000:ℚ) (15774579664463,15785334031165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33001191296755,33186696905391), powerIntervalFromScaled (56571/32000:ℚ) (33655454433992,33847757260226)⟩,⟨powerIntervalFromScaled (204983565322596709/125000000000000000:ℚ) (20662700504371,20685134032294), powerIntervalFromScaled (1751315438091908923/1000000000000000000:ℚ) (22755482423011,22783474320869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993)⟩,⟨powerIntervalFromScaled (680836588091365411/500000000000000000:ℚ) (15729820325107,15740477303764), powerIntervalFromScaled (730695510227763397/500000000000000000:ℚ) (17448580260096,17463109132177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29824330672631,29977729560099), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034)⟩,⟨powerIntervalFromScaled (648328894660315411/500000000000000000:ℚ) (14640216878071,14648563300631), powerIntervalFromScaled (699279051829813397/500000000000000000:ℚ) (16358953599396,16370996722010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (33655454433992,33847757260226), powerIntervalFromScaled (5709/3200:ℚ) (34316535620974,34515767780778)⟩,⟨powerIntervalFromScaled (839885082728365411/500000000000000000:ℚ) (21404584852058,21428954023471), powerIntervalFromScaled (896599329767013397/500000000000000000:ℚ) (23558430411691,23588633044057)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383)⟩,⟨powerIntervalFromScaled (695645868931099953/500000000000000000:ℚ) (16234393161093,16246158921105), powerIntervalFromScaled (186589663756544063/125000000000000000:ℚ) (18000124068207,18015950460374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617)⟩,⟨powerIntervalFromScaled (664540550837099953/500000000000000000:ℚ) (15180491064660,15189968517413), powerIntervalFromScaled (179097567409469063/125000000000000000:ℚ) (16949653726414,16963031350343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34316535620974,34515767780778), powerIntervalFromScaled (57609/32000:ℚ) (34984442957150,35190737358955)⟩,⟨powerIntervalFromScaled (859859403659249953/500000000000000000:ℚ) (22155639110059,22182007117850), powerIntervalFromScaled (229392306038694063/125000000000000000:ℚ) (24371292943439,24403775405350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721)⟩,⟨powerIntervalFromScaled (284162144940870311/200000000000000000:ℚ) (16742289111722,16755194690301), powerIntervalFromScaled (1523950143874182341/1000000000000000000:ℚ) (18555433888094,18572592250516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755)⟩,⟨powerIntervalFromScaled (272294548200450311/200000000000000000:ℚ) (15726423088706,15737072683390), powerIntervalFromScaled (1466978785877582341/1000000000000000000:ℚ) (17546559766708,17561317252737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34984442957150,35190737358955), powerIntervalFromScaled (3633/2000:ℚ) (35659184478160,35872674817413)⟩,⟨powerIntervalFromScaled (351942696142710311/200000000000000000:ℚ) (22915770609289,22944200477698), powerIntervalFromScaled (1877133716243382341/1000000000000000000:ℚ) (25193975955732,25228807183696)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327)⟩,⟨powerIntervalFromScaled (1464026074727624299/1000000000000000000:ℚ) (17494763241535,17509399769149), powerIntervalFromScaled (763014862459003021/500000000000000000:ℚ) (18592598576053,18609846979645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755), powerIntervalFromScaled (9451011543/5482127360:ℚ) (31901208684329,32075425761110)⟩,⟨powerIntervalFromScaled (1407628767637724299/1000000000000000000:ℚ) (16514868211297,16527260515453), powerIntervalFromScaled (735283544948153021/500000000000000000:ℚ) (17609571478301,17624476422012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35659184478160,35872674817413), powerIntervalFromScaled (4671/2560:ℚ) (35999120551932,36216259240177)⟩,⟨powerIntervalFromScaled (1813550337447424299/1000000000000000000:ℚ) (23951782845390,23983083547139), powerIntervalFromScaled (942325218901503021/500000000000000000:ℚ) (25342143023079,25377401588635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699)⟩,⟨powerIntervalFromScaled (73942854344499253/50000000000000000:ℚ) (17755421085700,17770668635521), powerIntervalFromScaled (1541425559418168557/1000000000000000000:ℚ) (18868476468794,18886396724838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (31901208684329,32075425761110), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046)⟩,⟨powerIntervalFromScaled (71197783251569253/50000000000000000:ℚ) (16796693176885,16809722230519), powerIntervalFromScaled (1487489013752868557/1000000000000000000:ℚ) (17907692946277,17923300103970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/2560:ℚ) (35999120551932,36216259240177), powerIntervalFromScaled (58647/32000:ℚ) (36340768156906,36561588910715)⟩,⟨powerIntervalFromScaled (91687342589584253/50000000000000000:ℚ) (24344180916914,24376586674954), powerIntervalFromScaled (1905520733719768557/1000000000000000000:ℚ) (25754978520376,25791434598063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882)⟩,⟨powerIntervalFromScaled (93353919186204019/62500000000000000:ℚ) (18016853925787,18032720075112), powerIntervalFromScaled (778398578645276631/500000000000000000:ℚ) (19145207657457,19163807917940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32508239471483,32688664323504)⟩,⟨powerIntervalFromScaled (90017138855097769/62500000000000000:ℚ) (17079887074958,17093563109033), powerIntervalFromScaled (752202041876376631/500000000000000000:ℚ) (18207281752442,18223602073673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36340768156906,36561588910715), powerIntervalFromScaled (117813/64000:ℚ) (36684128280063,36908664912892)⟩,⟨powerIntervalFromScaled (115872156773722769/62500000000000000:ℚ) (24738821911231,24772348607243), powerIntervalFromScaled (963202071345776631/500000000000000000:ℚ) (26170193746447,26207864248320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093)⟩,⟨powerIntervalFromScaled (188555349524171907/125000000000000000:ℚ) (18279046573862,18295538830900), powerIntervalFromScaled (786072182879261791/500000000000000000:ℚ) (19422776519740,19442064865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32508239471483,32688664323504), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777)⟩,⟨powerIntervalFromScaled (182073039215609407/125000000000000000:ℚ) (17364436272926,17378769471188), powerIntervalFromScaled (760656081713461791/500000000000000000:ℚ) (18508324000834,18525368387611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117813/64000:ℚ) (36684128280063,36908664912892), powerIntervalFromScaled (29583/16000:ℚ) (37029201904593,37257488326456)⟩,⟨powerIntervalFromScaled (234271649322859407/125000000000000000:ℚ) (25135695155137,25170358649553), powerIntervalFromScaled (973650270297411791/500000000000000000:ℚ) (26587777918374,26626679736758)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745)⟩,⟨powerIntervalFromScaled (761598608659352217/500000000000000000:ℚ) (18541983998970,18559109803001), powerIntervalFromScaled (15874670337928551/10000000000000000:ℚ) (19701167589544,19721152031683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33121344044221,33308093357544)⟩,⟨powerIntervalFromScaled (736442909405552217/500000000000000000:ℚ) (17650327306055,17665327805088), powerIntervalFromScaled (15382131179727551/10000000000000000:ℚ) (18810805961514,18828585268327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37029201904593,37257488326456), powerIntervalFromScaled (118851/64000:ℚ) (37375990009922,37608060227074)⟩,⟨powerIntervalFromScaled (947201399621702217/500000000000000000:ℚ) (25534790118740,25570606250757), powerIntervalFromScaled (19682098049257551/10000000000000000:ℚ) (27007720395289,27047870402769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471)⟩,⟨powerIntervalFromScaled (1537925834698229873/1000000000000000000:ℚ) (18805651323672,18823418045215), powerIntervalFromScaled (801382506038178971/500000000000000000:ℚ) (19980365553574,20001054031687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33121344044221,33308093357544), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897)⟩,⟨powerIntervalFromScaled (1489178616071229873/1000000000000000000:ℚ) (17937546873059,17953224762346), powerIntervalFromScaled (777553407109478971/500000000000000000:ℚ) (19114714066269,19133239100130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (37375990009922,37608060227074), powerIntervalFromScaled (11937/6400:ℚ) (37724493571749,37960381686360)⟩,⟨powerIntervalFromScaled (1914643212641329873/1000000000000000000:ℚ) (25936096411829,25973080999426), powerIntervalFromScaled (994565907382628971/500000000000000000:ℚ) (27430010674815,27471425724231)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139)⟩,⟨powerIntervalFromScaled (194078564274872207/125000000000000000:ℚ) (19070033820672,19088448761649), powerIntervalFromScaled (1618038152968839621/1000000000000000000:ℚ) (20260355248037,20281755631630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33740529332862,33933720470368)⟩,⟨powerIntervalFromScaled (188182823260859707/125000000000000000:ℚ) (18226081831872,18242447153850), powerIntervalFromScaled (1571993120591739621/1000000000000000000:ℚ) (19420034904488,19439316424964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37724493571749,37960381686360), powerIntervalFromScaled (119889/64000:ℚ) (38074713562072,38314453771916)⟩,⟨powerIntervalFromScaled (241861790808122207/125000000000000000:ℚ) (26339603780384,26377772620338), powerIntervalFromScaled (2010066450746539621/1000000000000000000:ℚ) (27854638389665,27897335314102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879)⟩,⟨powerIntervalFromScaled (1530571409358419/976562500000000:ℚ) (19335116909608,19354187303512), powerIntervalFromScaled (1633286310473267881/1000000000000000000:ℚ) (20541121655466,20563241743784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33740529332862,33933720470368), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963)⟩,⟨powerIntervalFromScaled (5944287542424301/3906250000000000:ℚ) (18515919195576,18532981945702), powerIntervalFromScaled (1588871907081667881/1000000000000000000:ℚ) (19726755219182,19746803938440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (38074713562072,38314453771916), powerIntervalFromScaled (15051/8000:ℚ) (38426650949217,38670277547354)⟩,⟨powerIntervalFromScaled (30549313027837829/15625000000000000:ℚ) (26745302103210,26784670971113), powerIntervalFromScaled (2031013595020767881/1000000000000000000:ℚ) (28281593304296,28325588917085)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101)⟩,⟨powerIntervalFromScaled (1581955530476541371/1000000000000000000:ℚ) (19600886153899,19620619165960), powerIntervalFromScaled (1648509340203288921/1000000000000000000:ℚ) (20822649901646,20845497423817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34365802215265,34565553212186)⟩,⟨powerIntervalFromScaled (1538003573786841371/1000000000000000000:ℚ) (18807046128479,18824816255290), powerIntervalFromScaled (1605743045211788921/1000000000000000000:ℚ) (20034861903162,20055688486007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38426650949217,38670277547354), powerIntervalFromScaled (120927/64000:ℚ) (38780306697874,39027854072337)⟩,⟨powerIntervalFromScaled (1975428229008241371/1000000000000000000:ℚ) (27153181388671,27193766038950), powerIntervalFromScaled (2051973131226888921/1000000000000000000:ℚ) (28710865311752,28756176406464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515)⟩,⟨powerIntervalFromScaled (399144901585363689/250000000000000000:ℚ) (19867327257730,19887729985089), powerIntervalFromScaled (207963387418938683/125000000000000000:ℚ) (21104925252649,21128507867835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34365802215265,34565553212186), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069)⟩,⟨powerIntervalFromScaled (388565089905888689/250000000000000000:ℚ) (19099449942343,19117937347520), powerIntervalFromScaled (202825801000863683/125000000000000000:ℚ) (20344341995358,20365957059280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (38780306697874,39027854072337), powerIntervalFromScaled (60723/32000:ℚ) (39135681769119,39387184402607)⟩,⟨powerIntervalFromScaled (498927701971113689/250000000000000000:ℚ) (27563231771568,27605047937505), powerIntervalFromScaled (259118118057588683/125000000000000000:ℚ) (29142444430576,29189087781022)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151)⟩,⟨powerIntervalFromScaled (201397152805906747/125000000000000000:ℚ) (20134426063131,20155505535005), powerIntervalFromScaled (419719861664501091/250000000000000000:ℚ) (21387933111949,21412258409490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199)⟩,⟨powerIntervalFromScaled (196313481808156747/125000000000000000:ℚ) (19393118092747,19412332631186), powerIntervalFromScaled (409865467490701091/250000000000000000:ℚ) (20655182677257,20677596792475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39135681769119,39387184402607), powerIntervalFromScaled (24393/12800:ℚ) (39492777120447,39748269590015)⟩,⟨powerIntervalFromScaled (252000458430631747/125000000000000000:ℚ) (27975443510095,28018506903846), powerIntervalFromScaled (523482230311101091/250000000000000000:ℚ) (29576320801820,29624313162051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380)⟩,⟨powerIntervalFromScaled (101609265740253933/62500000000000000:ℚ) (20402168547149,20423931725006), powerIntervalFromScaled (423506560595153937/250000000000000000:ℚ) (21671659017647,21696734517217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745)⟩,⟨powerIntervalFromScaled (99171621607266433/62500000000000000:ℚ) (19688038175591,19707989655467), powerIntervalFromScaled (414077326754278937/250000000000000000:ℚ) (20967371269483,20990594958993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39492777120447,39748269590015), powerIntervalFromScaled (30621/16000:ℚ) (39851593705800,40111110682554)⟩,⟨powerIntervalFromScaled (127269169124610183/62500000000000000:ℚ) (28389806982909,28434133295529), powerIntervalFromScaled (528731237374503937/250000000000000000:ℚ) (30012484686177,30061842790488)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (217/256:ℚ) (7020859864689,7032473543167)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380), powerIntervalFromScaled (748640984621/411159552000:ℚ) (35839393173061,36054815688298)⟩,⟨powerIntervalFromScaled (1648097107448000577/1000000000000000000:ℚ) (20815010179198,20837837885611), powerIntervalFromScaled (1693843614902567079/1000000000000000000:ℚ) (21668230999738,21693297401876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (35474698535351,35686215315174)⟩,⟨powerIntervalFromScaled (1610779060577500577/1000000000000000000:ℚ) (20127125667357,20148186571397), powerIntervalFromScaled (1656983577590167079/1000000000000000000:ℚ) (20979896736484,21003153053398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39851593705800,40111110682554), powerIntervalFromScaled (245487/128000:ℚ) (40031647758378,40293190019698)⟩,⟨powerIntervalFromScaled (2064424361590600577/1000000000000000000:ℚ) (28966851995950,29012952139616), powerIntervalFromScaled (2117681048042567079/1000000000000000000:ℚ) (30069889695238,30119428260734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7020859864689,7032473543167), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (35839393173061,36054815688298), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934)⟩,⟨powerIntervalFromScaled (827699884902141349/500000000000000000:ℚ) (20950479188290,20973658893632), powerIntervalFromScaled (1701359956112286159/1000000000000000000:ℚ) (21809459449136,21834901321590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (35474698535351,35686215315174), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486)⟩,⟨powerIntervalFromScaled (809465153016641349/500000000000000000:ℚ) (20276748664961,20298190911196), powerIntervalFromScaled (1665361204367486159/1000000000000000000:ℚ) (21135720717027,21159383872610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (245487/128000:ℚ) (40031647758378,40293190019698), powerIntervalFromScaled (123003/64000:ℚ) (40212132475594,40475708724390)⟩,⟨powerIntervalFromScaled (1037312614167991349/500000000000000000:ℚ) (29177111647180,29223862430816), powerIntervalFromScaled (2128145526357886159/1000000000000000000:ℚ) (30288165415288,30338391661057)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (219/256:ℚ) (7160063600002,7171249597176)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36142553058794,36361235707969)⟩,⟨powerIntervalFromScaled (207836966465632457/125000000000000000:ℚ) (21086103061653,21109636483700), powerIntervalFromScaled (1708869814125751681/1000000000000000000:ℚ) (21950857560754,21976676728091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486), powerIntervalFromScaled (59856406439/32892764160:ℚ) (35794959241023,36009904940752)⟩,⟨powerIntervalFromScaled (203384894466232457/125000000000000000:ℚ) (20426679977284,20448506011632), powerIntervalFromScaled (1673736737404051681/1000000000000000000:ℚ) (21291872345395,21315944922716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40212132475594,40475708724390), powerIntervalFromScaled (9861/5120:ℚ) (40393047975705,40658666926555)⟩,⟨powerIntervalFromScaled (260603575216932457/125000000000000000:ℚ) (29387906803354,29435312165257), powerIntervalFromScaled (2138612935984351681/1000000000000000000:ℚ) (30507004610548,30557922680351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7160063600002,7171249597176), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36142553058794,36361235707969), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923)⟩,⟨powerIntervalFromScaled (834992488892318809/500000000000000000:ℚ) (21221880090853,21245768938945), powerIntervalFromScaled (858186586041837231/500000000000000000:ℚ) (22092423579715,22118621857886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (35794959241023,36009904940752), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837)⟩,⟨powerIntervalFromScaled (817612798003768809/500000000000000000:ℚ) (20576918100988,20599130363530), powerIntervalFromScaled (841055080887537231/500000000000000000:ℚ) (21448350089570,21472834665835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/5120:ℚ) (40393047975705,40658666926555), powerIntervalFromScaled (61761/32000:ℚ) (40574394376750,40842064755888)⟩,⟨powerIntervalFromScaled (1047517234737868809/500000000000000000:ℚ) (29599236302343,29647300178168), powerIntervalFromScaled (1074541631740087231/500000000000000000:ℚ) (30726406109117,30778020144257)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (221/256:ℚ) (7300724158695,7311465193071)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36447068015808,36669037519154)⟩,⟨powerIntervalFromScaled (1677267492638076401/1000000000000000000:ℚ) (21357808575282,21382054550329), powerIntervalFromScaled (861935006607325553/500000000000000000:ℚ) (22234155758959,22260734955307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36116747346106,36335152013395)⟩,⟨powerIntervalFromScaled (1643369613283476401/1000000000000000000:ℚ) (20727461540750,20750062465735), powerIntervalFromScaled (845240731319375553/500000000000000000:ℚ) (21605152425494,21630051572055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40574394376750,40842064755888), powerIntervalFromScaled (247563/128000:ℚ) (40756171796551,41025902341844)⟩,⟨powerIntervalFromScaled (2105242819317576401/1000000000000000000:ℚ) (29811098988911,29859825311673), powerIntervalFromScaled (1079778247741825553/500000000000000000:ℚ) (30946368745940,30998682885264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7300724158695,7311465193071), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36447068015808,36669037519154), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858)⟩,⟨powerIntervalFromScaled (1684543261020349013/1000000000000000000:ℚ) (21493886822076,21518491616571), powerIntervalFromScaled (346272064166784709/200000000000000000:ℚ) (22376052359155,22403014272427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36116747346106,36335152013395), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875)⟩,⟨powerIntervalFromScaled (1651511194050149013/1000000000000000000:ℚ) (20878308809151,20901300824997), powerIntervalFromScaled (339770125047124709/200000000000000000:ℚ) (21762277836987,21787594119341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247563/128000:ℚ) (40756171796551,41025902341844), powerIntervalFromScaled (124041/64000:ℚ) (40938380352716,41210179813647)⟩,⟨powerIntervalFromScaled (2115453639094649013/1000000000000000000:ℚ) (30023493714626,30072886414703), powerIntervalFromScaled (434006523742564709/200000000000000000:ℚ) (31166891362742,31219909742640)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (223/256:ℚ) (7442843396123,7453122033166)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36752938738175,36978221884070)⟩,⟨powerIntervalFromScaled (845906133872701673/500000000000000000:ℚ) (21630113146036,21655078444066), powerIntervalFromScaled (434711019585785183/250000000000000000:ℚ) (22518111648639,22545458068995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36440063685124,36661957449520)⟩,⟨powerIntervalFromScaled (829825162437651673/500000000000000000:ℚ) (21029458426598,21052843955899), powerIntervalFromScaled (426804408722035183/250000000000000000:ℚ) (21919724815658,21945460793450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40938380352716,41210179813647), powerIntervalFromScaled (248601/128000:ℚ) (41121020162639,41394897300288)⟩,⟨powerIntervalFromScaled (1062833458356751673/500000000000000000:ℚ) (30236419337802,30286482342932), powerIntervalFromScaled (545127904991235183/250000000000000000:ℚ) (31387972807956,31441699562363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7442843396123,7453122033166), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36752938738175,36978221884070), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666)⟩,⟨powerIntervalFromScaled (339814899541229451/200000000000000000:ℚ) (21766485869571,21791813346828), powerIntervalFromScaled (1746321269229205413/1000000000000000000:ℚ) (22660331903336,22688064612357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36440063685124,36661957449520), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367)⟩,⟨powerIntervalFromScaled (333557398480209451/200000000000000000:ℚ) (21180908921232,21204690380761), powerIntervalFromScaled (1715582476999305413/1000000000000000000:ℚ) (22077491860806,22103650087837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248601/128000:ℚ) (41121020162639,41394897300288), powerIntervalFromScaled (1557/800:ℚ) (41304091343500,41580054930526)⟩,⟨powerIntervalFromScaled (427176528030509451/200000000000000000:ℚ) (30449874723410,30500611958700), powerIntervalFromScaled (2190993486115205413/1000000000000000000:ℚ) (31609611936638,31664051197033)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (225/256:ℚ) (7586423153255,7596221806424)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37060165917597,37288789562360)⟩,⟨powerIntervalFromScaled (213291241984108993/125000000000000000:ℚ) (21903003322608,21928694646398), powerIntervalFromScaled (1753791877063523051/1000000000000000000:ℚ) (22802711406687,22830832177388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36764909089564,36990322162248)⟩,⟨powerIntervalFromScaled (209490147917871493/125000000000000000:ℚ) (21332658828834,21356838629550), powerIntervalFromScaled (1723945137052323051/1000000000000000000:ℚ) (22235577479345,22262160503573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41304091343500,41580054930526), powerIntervalFromScaled (249639/128000:ℚ) (41487594012267,41765652832890)⟩,⟨powerIntervalFromScaled (268262599682671493/125000000000000000:ℚ) (30663858743009,30715274130930), powerIntervalFromScaled (2201478204116523051/1000000000000000000:ℚ) (31831807610405,31886963505811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7586423153255,7596221806424), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37060165917597,37288789562360), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711)⟩,⟨powerIntervalFromScaled (342715713458587409/200000000000000000:ℚ) (22039663842525,22065720671783), powerIntervalFromScaled (352251177100337381/200000000000000000:ℚ) (22945248449588,22973759046424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36764909089564,36990322162248), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792)⟩,⟨powerIntervalFromScaled (336810576897927409/200000000000000000:ℚ) (21484706692746,21509287239797), powerIntervalFromScaled (346461120121957381/200000000000000000:ℚ) (22393980185715,22420990549255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (249639/128000:ℚ) (41487594012267,41765652832890), powerIntervalFromScaled (125079/64000:ℚ) (41671528285694,41951691135676)⟩,⟨powerIntervalFromScaled (431264275351987409/200000000000000000:ℚ) (30878370274667,30930467735060), powerIntervalFromScaled (442393152199637381/200000000000000000:ℚ) (32054558697345,32110435354332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (227/256:ℚ) (7731465256916,7740766188682)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37368750243425,37600741311115)⟩,⟨powerIntervalFromScaled (860410188545159771/500000000000000000:ℚ) (22176465774090,22202889759387), powerIntervalFromScaled (1768713278281663109/1000000000000000000:ℚ) (23087941330300,23116843509179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37091284387898,37320247061425)⟩,⟨powerIntervalFromScaled (846091041350859771/500000000000000000:ℚ) (21637051063779,21662034756508), powerIntervalFromScaled (1740663853312663109/1000000000000000000:ℚ) (22552698501791,22580138740925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41671528285694,41951691135676), powerIntervalFromScaled (250677/128000:ℚ) (41855894280327,42138169966953)⟩,⟨powerIntervalFromScaled (1083272183118959771/500000000000000000:ℚ) (31093408202893,31146191652967), powerIntervalFromScaled (2222456143865463109/1000000000000000000:ℚ) (32277864071961,32334465614643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7731465256916,7740766188682), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37368750243425,37600741311115), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814)⟩,⟨powerIntervalFromScaled (432013837616081097/250000000000000000:ℚ) (22313407469380,22340200252935), powerIntervalFromScaled (444041009806059899/250000000000000000:ℚ) (23230788354404,23260083862695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37091284387898,37320247061425), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371)⟩,⟨powerIntervalFromScaled (425077191227906097/250000000000000000:ℚ) (21789690500140,21815079732087), powerIntervalFromScaled (437254970219984899/250000000000000000:ℚ) (22711730956813,22739603601987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (41855894280327,42138169966953), powerIntervalFromScaled (62799/32000:ℚ) (42040692112500,42325089454563)⟩,⟨powerIntervalFromScaled (544192438538631097/250000000000000000:ℚ) (31308971418570,31362444772907), powerIntervalFromScaled (558237334974784899/250000000000000000:ℚ) (32501722615099,32559053165138)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37678692402674,37914077884889)⟩,⟨powerIntervalFromScaled (347056694537871363/200000000000000000:ℚ) (22450487287717,22477650503411), powerIntervalFromScaled (1783608152231311177/1000000000000000000:ℚ) (23373787834712,23403478411256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371), powerIntervalFromScaled (305582706557/164463820800:ℚ) (37419190405604,37651733053652)⟩,⟨powerIntervalFromScaled (341686583624451363/200000000000000000:ℚ) (21942623567332,21968420726243), powerIntervalFromScaled (1757373669107611177/1000000000000000000:ℚ) (22871076087292,22899383663126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42040692112500,42325089454563), powerIntervalFromScaled (50343/25600:ℚ) (42225921898338,42512449726117)⟩,⟨powerIntervalFromScaled (437399505767391363/200000000000000000:ℚ) (31525058818872,31579225989429), powerIntervalFromScaled (2243445336354111177/1000000000000000000:ℚ) (32726133213867,32784196890471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37678692402674,37914077884889), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268)⟩,⟨powerIntervalFromScaled (348500945822841913/200000000000000000:ℚ) (22587703595605,22615238868988), powerIntervalFromScaled (895522800642945079/500000000000000000:ℚ) (23516938091220,23547025466339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (37419190405604,37651733053652), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088)⟩,⟨powerIntervalFromScaled (343310905881441913/200000000000000000:ℚ) (22095848838097,22122056305923), powerIntervalFromScaled (882862601933945079/500000000000000000:ℚ) (23030732436935,23059477462222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (42225921898338,42512449726117), powerIntervalFromScaled (126117/64000:ℚ) (42411583753757,42700250909003)⟩,⟨powerIntervalFromScaled (439445535736121913/200000000000000000:ℚ) (31741669307212,31796534203318), powerIntervalFromScaled (1126972060279695079/500000000000000000:ℚ) (32951094761581,33009895681508)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37989993080038,38228800035720)⟩,⟨powerIntervalFromScaled (1093574440725647/625000000000000:ℚ) (22725054766657,22752963714961), powerIntervalFromScaled (359695274090188499/200000000000000000:ℚ) (23660237451029,23690723346538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37748627965196,37984781042303)⟩,⟨powerIntervalFromScaled (2155841982386919/1250000000000000:ℚ) (22249364892319,22275985045228), powerIntervalFromScaled (354814894221848499/200000000000000000:ℚ) (23190698556579,23219883544290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42411583753757,42700250909003), powerIntervalFromScaled (252753/128000:ℚ) (42597677794467,42888493130381)⟩,⟨powerIntervalFromScaled (2759325240184919/1250000000000000:ℚ) (31958801793160,32014368321524), powerIntervalFromScaled (452889135983408499/200000000000000000:ℚ) (33176606157693,33236148435246)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37989993080038,38228800035720), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859)⟩,⟨powerIntervalFromScaled (35138531726498879/20000000000000000:ℚ) (22862539181531,22890823413680), powerIntervalFromScaled (902950221934217283/500000000000000000:ℚ) (23803684248280,23834570377494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37748627965196,37984781042303), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719)⟩,⟨powerIntervalFromScaled (34655801496814879/20000000000000000:ℚ) (22403170316943,22430205525319), powerIntervalFromScaled (891210728427217283/500000000000000000:ℚ) (23350973004087,23380600461375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (42597677794467,42888493130381), powerIntervalFromScaled (31659/16000:ℚ) (42784204135970,43077176517188)⟩,⟨powerIntervalFromScaled (44353901155356879/20000000000000000:ℚ) (32176455192382,32232727257090), powerIntervalFromScaled (1137475000950667283/500000000000000000:ℚ) (33402666307717,33462954054750)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38302652957913,38544908513144)⟩,⟨powerIntervalFromScaled (1764127158173603713/1000000000000000000:ℚ) (23000155227873,23028816344497), powerIntervalFromScaled (1813317805759333171/1000000000000000000:ℚ) (23947276824101,23978564891846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38079597886238,38319391927559)⟩,⟨powerIntervalFromScaled (1740903983481203713/1000000000000000000:ℚ) (22557263705919,22584716334368), powerIntervalFromScaled (1790766147200833171/1000000000000000000:ℚ) (23511554344296,23541626772500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42784204135970,43077176517188), powerIntervalFromScaled (253791/128000:ℚ) (42971162893560,43266301196134)⟩,⟨powerIntervalFromScaled (2227932264135503713/1000000000000000000:ℚ) (32394628426580,32451609929101), powerIntervalFromScaled (2285457074058333171/1000000000000000000:ℚ) (33629274123172,33690311449087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38302652957913,38544908513144), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881)⟩,⟨powerIntervalFromScaled (1771320806346061289/1000000000000000000:ℚ) (23137901300244,23166940893686), powerIntervalFromScaled (1820728440422565073/1000000000000000000:ℚ) (24091013526539,24122705229163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38079597886238,38319391927559), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850)⟩,⟨powerIntervalFromScaled (1749015299178561289/1000000000000000000:ℚ) (22711643660102,22739516067460), powerIntervalFromScaled (1799108528319465073/1000000000000000000:ℚ) (23672441148931,23702961043578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (42971162893560,43266301196134), powerIntervalFromScaled (25431/12800:ℚ) (43158554182329,43455867293709)⟩,⟨powerIntervalFromScaled (2238171799910761289/1000000000000000000:ℚ) (32613320423410,32671015262592), powerIntervalFromScaled (2295966884005365073/1000000000000000000:ℚ) (33856428521522,33918219533273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38616672716408,38862404064221)⟩,⟨powerIntervalFromScaled (1778507516552455149/1000000000000000000:ℚ) (23275775800063,23305195454394), powerIntervalFromScaled (914066166116957423/500000000000000000:ℚ) (24234892710491,24266989735873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38412100985372,38655566606422)⟩,⟨powerIntervalFromScaled (1757124009347655149/1000000000000000000:ℚ) (22866308787196,22894603326530), powerIntervalFromScaled (903724293227007423/500000000000000000:ℚ) (23833631996531,23864601847342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43158554182329,43455867293709), powerIntervalFromScaled (254829/128000:ℚ) (43346378117162,43645874936180)⟩,⟨powerIntervalFromScaled (2248413653818855149/1000000000000000000:ℚ) (32832530116441,32890942188519), powerIntervalFromScaled (1153239709714907423/500000000000000000:ℚ) (34084128426099,34146677228189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38616672716408,38862404064221), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160)⟩,⟨powerIntervalFromScaled (55802727330414843/31250000000000000:ℚ) (23413777135545,23443578426572), powerIntervalFromScaled (917764732822956053/500000000000000000:ℚ) (24378912737652,24411416765214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38412100985372,38655566606422), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909)⟩,⟨powerIntervalFromScaled (55163440670927343/31250000000000000:ℚ) (23021257701670,23049976720284), powerIntervalFromScaled (907893153960406053/500000000000000000:ℚ) (23995125472385,24026547763279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (43346378117162,43645874936180), powerIntervalFromScaled (63837/32000:ℚ) (43534634812740,43836324249591)⟩,⟨powerIntervalFromScaled (70583056707771093/31250000000000000:ℚ) (33052256445075,33111389643668), powerIntervalFromScaled (1158497334044506053/500000000000000000:ℚ) (34312372766053,34375683460539)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38932053033364,39181287433542)⟩,⟨powerIntervalFromScaled (896430033129461679/500000000000000000:ℚ) (23551903721642,23582088216921), powerIntervalFromScaled (1842919825187003821/1000000000000000000:ℚ) (24523071976455,24555984677168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909), powerIntervalFromScaled (91359778249/48371712000:ℚ) (38746138076343,38993305972749)⟩,⟨powerIntervalFromScaled (886666781545961679/500000000000000000:ℚ) (23176489024695,23205634864137), powerIntervalFromScaled (1824121679107703821/1000000000000000000:ℚ) (24156920168455,24188797377549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43534634812740,43836324249591), powerIntervalFromScaled (255867/128000:ℚ) (43723324383544,44027215359768)⟩,⟨powerIntervalFromScaled (1134452135626361679/500000000000000000:ℚ) (33272498354490,33332356570607), powerIntervalFromScaled (2327512617809603821/1000000000000000000:ℚ) (34541160476293,34605237162783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38932053033364,39181287433542), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061)⟩,⟨powerIntervalFromScaled (1800025877528500867/1000000000000000000:ℚ) (23690153979975,23720723238821), powerIntervalFromScaled (185030339546073939/100000000000000000:ℚ) (24667368802007,24700691838405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (38746138076343,38993305972749), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186)⟩,⟨powerIntervalFromScaled (1781434381826400867/1000000000000000000:ℚ) (23332001384059,23361576380124), powerIntervalFromScaled (183245468647323939/100000000000000000:ℚ) (24319014683298,24351349282915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (43723324383544,44027215359768), powerIntervalFromScaled (128193/64000:ℚ) (43912446943849,44218548392315)⟩,⟨powerIntervalFromScaled (2279153012546500867/1000000000000000000:ℚ) (33493254795585,33553841917623), powerIntervalFromScaled (233803325648613939/100000000000000000:ℚ) (34770490497408,34835337273063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39248794584368,39501559363257)⟩,⟨powerIntervalFromScaled (1807184694370080521/1000000000000000000:ℚ) (23828526338787,23859481912285), powerIntervalFromScaled (928840080572628937/500000000000000000:ℚ) (24811801596033,24845536622222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39081709970011,39332610917269)⟩,⟨powerIntervalFromScaled (1789532545349980521/1000000000000000000:ℚ) (23487793414109,23517799896844), powerIntervalFromScaled (920392658273228937/500000000000000000:ℚ) (24481407622011,24514202078683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43912446943849,44218548392315), powerIntervalFromScaled (51381/25600:ℚ) (44102002607732,44410323472618)⟩,⟨powerIntervalFromScaled (2289404027507680521/1000000000000000000:ℚ) (33714524724910,33775844638659), powerIntervalFromScaled (1174278286040678937/500000000000000000:ℚ) (35000361775627,35065982735163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39248794584368,39501559363257), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518)⟩,⟨powerIntervalFromScaled (14174503928434419/7812500000000000:ℚ) (23967019232880,23998362663900), powerIntervalFromScaled (466262526748146461/250000000000000000:ℚ) (24956368746820,24990517408486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39081709970011,39332610917269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855)⟩,⟨powerIntervalFromScaled (56175876293872051/31250000000000000:ℚ) (23643863755689,23674304049398), powerIntervalFromScaled (462278388981571461/250000000000000000:ℚ) (24644097596160,24677354370630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (44102002607732,44410323472618), powerIntervalFromScaled (16089/8000:ℚ) (44291991489065,44602540725845)⟩,⟨powerIntervalFromScaled (2245759087085943/976562500000000:ℚ) (33936307104619,33998363693263), powerIntervalFromScaled (589770638156321461/250000000000000000:ℚ) (35230773262757,35297172498444)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39566898042773,39823220593084)⟩,⟨powerIntervalFromScaled (1821481289060325961/1000000000000000000:ℚ) (24105631103558,24137363926759), powerIntervalFromScaled (1872413217828135229/1000000000000000000:ℚ) (25101068649160,25135632583584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39418817474385,39673482327609)⟩,⟨powerIntervalFromScaled (1805720857792525961/1000000000000000000:ℚ) (23800211056051,23831087479300), powerIntervalFromScaled (1857439391280635229/1000000000000000000:ℚ) (24807083223707,24840804770935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44291991489065,44602540725845), powerIntervalFromScaled (257943/128000:ℚ) (44482413701524,44795200276947)⟩,⟨powerIntervalFromScaled (2309912834652025961/1000000000000000000:ℚ) (34158600902397,34221398046514), powerIntervalFromScaled (2369611186214435229/1000000000000000000:ℚ) (35461723916119,35528905517783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39566898042773,39823220593084), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041)⟩,⟨powerIntervalFromScaled (365723807844421667/200000000000000000:ℚ) (24244360398565,24276484140413), powerIntervalFromScaled (939884739274713351/500000000000000000:ℚ) (25245899704286,25280880540349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39418817474385,39673482327609), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002)⟩,⟨powerIntervalFromScaled (362762196476661667/200000000000000000:ℚ) (23956833968807,23988148834431), powerIntervalFromScaled (932881404672763351/500000000000000000:ℚ) (24970363128942,25004551898108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (44482413701524,44795200276947), powerIntervalFromScaled (129231/64000:ℚ) (44673269358584,44988302250658)⟩,⟨powerIntervalFromScaled (464034121019441667/200000000000000000:ℚ) (34381405091418,34444946668983), powerIntervalFromScaled (1190071230505563351/500000000000000000:ℚ) (35693212698489,35761180753514)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041), powerIntervalFromScaled (262401513477/137053184000:ℚ) (39886364079709,40146271860330)⟩,⟨powerIntervalFromScaled (1835749739581185571/1000000000000000000:ℚ) (24383205572040,24415721750816), powerIntervalFromScaled (1887118874126651373/1000000000000000000:ℚ) (25390860319835,25426259678031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39757461394635,40015921088317)⟩,⟨powerIntervalFromScaled (1821898403105785571/1000000000000000000:ℚ) (24113731153852,24145486768957), powerIntervalFromScaled (1874083796925351373/1000000000000000000:ℚ) (25133935942434,25168594376942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44673269358584,44988302250658), powerIntervalFromScaled (258981/128000:ℚ) (44864558573522,45181846771496)⟩,⟨powerIntervalFromScaled (2330430605732985571/1000000000000000000:ℚ) (34604718650275,34669008536665), powerIntervalFromScaled (2390676365243251373/1000000000000000000:ℚ) (35925238578054,35993997171378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (39886364079709,40146271860330), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739)⟩,⟨powerIntervalFromScaled (9214366882296527/5000000000000000:ℚ) (24522165084456,24555075210265), powerIntervalFromScaled (947230694800540703/500000000000000000:ℚ) (25535948909779,25571768402223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39757461394635,40015921088317), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643)⟩,⟨powerIntervalFromScaled (9149915539759527/5000000000000000:ℚ) (24270901277315,24303099943284), powerIntervalFromScaled (941201170445740703/500000000000000000:ℚ) (25297800300951,25332930838433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (44864558573522,45181846771496), powerIntervalFromScaled (519/256:ℚ) (45056281459417,45375833963764)⟩,⟨powerIntervalFromScaled (11703464129203027/5000000000000000:ℚ) (34828540562939,34893582630930), powerIntervalFromScaled (1200606443601790703/500000000000000000:ℚ) (36157800528350,36227353742472)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739), powerIntervalFromScaled (790170967801/411159552000:ℚ) (40207193364103,40470713899909)⟩,⟨powerIntervalFromScaled (231248742030423751/125000000000000000:ℚ) (24661237402567,24694542977355), powerIntervalFromScaled (47544925252110739/25000000000000000:ℚ) (25681163894368,25717405124810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40097642533118,40359928080884)⟩,⟨powerIntervalFromScaled (229758135621773751/125000000000000000:ℚ) (24428343011471,24460987023971), powerIntervalFromScaled (47267960704548239/25000000000000000:ℚ) (25461954847403,25497559919723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45056281459417,45375833963764), powerIntervalFromScaled (260019/128000:ℚ) (45248438129151,45570263951553)⟩,⟨powerIntervalFromScaled (293869656844986251/125000000000000000:ℚ) (35052869818688,35118667938459), powerIntervalFromScaled (60293800381220739/25000000000000000:ℚ) (36390897528203,36461249443179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (40207193364103,40470713899909), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332)⟩,⟨powerIntervalFromScaled (928549702692380787/500000000000000000:ℚ) (24800420999355,24834123516916), powerIntervalFromScaled (954562860379606517/500000000000000000:ℚ) (25826503700098,25863168263929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40097642533118,40359928080884), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752)⟩,⟨powerIntervalFromScaled (923072161143130787/500000000000000000:ℚ) (24586055034704,24619146683687), powerIntervalFromScaled (949516022900606517/500000000000000000:ℚ) (25626398230788,25662480264047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (45248438129151,45570263951553), powerIntervalFromScaled (130269/64000:ℚ) (45441028695410,45765136858739)⟩,⟨powerIntervalFromScaled (1180611940944780787/500000000000000000:ℚ) (35277705412066,35344263451203), powerIntervalFromScaled (1211146868899956517/500000000000000000:ℚ) (36624528561690,36695683255139)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332), powerIntervalFromScaled (793137395171/411159552000:ℚ) (40529386562690,40796547444355)⟩,⟨powerIntervalFromScaled (1864201770398701811/1000000000000000000:ℚ) (24939714353977,24973815299965), powerIntervalFromScaled (239555938359626357/125000000000000000:ℚ) (25971966759637,26009056243903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40439361689400,40705504183771)⟩,⟨powerIntervalFromScaled (1854220808062101811/1000000000000000000:ℚ) (24744036031432,24777577601144), powerIntervalFromScaled (238417897602326357/125000000000000000:ℚ) (25791129106110,25827690520648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45441028695410,45765136858739), powerIntervalFromScaled (261057/128000:ℚ) (45634053270684,45960452808985)⟩,⟨powerIntervalFromScaled (2371492696686101811/1000000000000000000:ℚ) (35503046342823,35570368166318), powerIntervalFromScaled (304104755417501357/125000000000000000:ℚ) (36858692618062,36930654165162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (40529386562690,40796547444355), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174)⟩,⟨powerIntervalFromScaled (1871297017864013659/1000000000000000000:ℚ) (25079115951716,25113616803657), powerIntervalFromScaled (1923762353758540497/1000000000000000000:ℚ) (26117551511785,26155067495193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40439361689400,40705504183771), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279)⟩,⟨powerIntervalFromScaled (1862294530535013659/1000000000000000000:ℚ) (24902284692047,24936278461031), powerIntervalFromScaled (1915651820369040497/1000000000000000000:ℚ) (25956146134346,25993189344748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (45634053270684,45960452808985), powerIntervalFromScaled (32697/16000:ℚ) (45827511967269,46156211925744)⟩,⟨powerIntervalFromScaled (2381763688663413659/1000000000000000000:ℚ) (35728891615864,35796981086118), powerIntervalFromScaled (2443384920415540497/1000000000000000000:ℚ) (37093388691721,37166161165212)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174), powerIntervalFromScaled (265367940847/137053184000:ℚ) (40852944340034,41123773223842)⟩,⟨powerIntervalFromScaled (11739907090139109/6250000000000000:ℚ) (25218624283927,25253526511229), powerIntervalFromScaled (1931070246793104643/1000000000000000000:ℚ) (26263256401425,26301200454357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40782619660271,41052650272426)⟩,⟨powerIntervalFromScaled (5844892118742367/3125000000000000:ℚ) (25060799712856,25095247953959), powerIntervalFromScaled (1923957951651504643/1000000000000000000:ℚ) (26121447982367,26158975397467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45827511967269,46156211925744), powerIntervalFromScaled (52419/25600:ℚ) (46021404897266,46352414332257)⟩,⟨powerIntervalFromScaled (14950230296202859/6250000000000000:ℚ) (35955240241199,36024101218023), powerIntervalFromScaled (2453934357634604643/1000000000000000000:ℚ) (37328615782148,37402203252334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (40852944340034,41123773223842), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264)⟩,⟨powerIntervalFromScaled (942733053388749891/500000000000000000:ℚ) (25358237847990,25393542911955), powerIntervalFromScaled (38767423428750547/20000000000000000:ℚ) (26409079879462,26447453563984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40782619660271,41052650272426), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176)⟩,⟨powerIntervalFromScaled (939216819400599891/500000000000000000:ℚ) (25219579796029,25254484776405), powerIntervalFromScaled (38645231238574547/20000000000000000:ℚ) (26287033322887,26325047345770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (46021404897266,46352414332257), powerIntervalFromScaled (131307/64000:ℚ) (46215732172584,46549060151555)⟩,⟨powerIntervalFromScaled (1201156081250349891/500000000000000000:ℚ) (36182091233892,36251727574512), powerIntervalFromScaled (49289726873332547/20000000000000000:ℚ) (37564372893859,37638779428607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264), powerIntervalFromScaled (799070249911/411159552000:ℚ) (41177867358537,41452391966200)⟩,⟨powerIntervalFromScaled (946269960847699349/500000000000000000:ℚ) (25497955147253,25533664501087), powerIntervalFromScaled (1945665113216115737/1000000000000000000:ℚ) (26555020402788,26593825272660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41127417239773,41401367219307)⟩,⟨powerIntervalFromScaled (943249500677649349/500000000000000000:ℚ) (25378623649533,25413987630647), powerIntervalFromScaled (1940562638526815737/1000000000000000000:ℚ) (26452900834405,26491403862414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46215732172584,46549060151555), powerIntervalFromScaled (263133/128000:ℚ) (46410493904937,46746149506460)⟩,⟨powerIntervalFromScaled (1206294811835699349/500000000000000000:ℚ) (36409443614009,36479859173064), powerIntervalFromScaled (2475040867242115737/1000000000000000000:ℚ) (37800659036358,37875888701099)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (41177867358537,41452391966200), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265)⟩,⟨powerIntervalFromScaled (1899606566003190817/1000000000000000000:ℚ) (25637774690994,25673889779822), powerIntervalFromScaled (976476028859878917/500000000000000000:ℚ) (26701076434224,26740314034910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41127417239773,41401367219307), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415)⟩,⟨powerIntervalFromScaled (1894561554126790817/1000000000000000000:ℚ) (25537929987075,25573755224712), powerIntervalFromScaled (974430584417378917/500000000000000000:ℚ) (26619049201153,26658043625890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (46410493904937,46746149506460), powerIntervalFromScaled (65913/32000:ℚ) (46605690205851,46943682519586)⟩,⟨powerIntervalFromScaled (2422869220643190817/1000000000000000000:ℚ) (36637296406564,36708495036111), powerIntervalFromScaled (1242798958575928917/500000000000000000:ℚ) (38037473224084,38113530081817)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265), powerIntervalFromScaled (802036677281/411159552000:ℚ) (41504156278460,41782404396929)⟩,⟨powerIntervalFromScaled (1906666026588702001/1000000000000000000:ℚ) (25777694994363,25814217255236), powerIntervalFromScaled (980115995302735753/500000000000000000:ℚ) (26847246442472,26886918311152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41473755219215,41751655893909)⟩,⟨powerIntervalFromScaled (1902621285640002001/1000000000000000000:ℚ) (25697497528052,25733786272320), powerIntervalFromScaled (978578570151735753/500000000000000000:ℚ) (26785477113030,26824965320363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46605690205851,46943682519586), powerIntervalFromScaled (264171/128000:ℚ) (46801321186656,47141659313337)⟩,⟨powerIntervalFromScaled (2433150943210002001/1000000000000000000:ℚ) (36865648641486,36937634191001), powerIntervalFromScaled (1248078741123135753/500000000000000000:ℚ) (38274814476361,38351702587649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (41504156278460,41782404396929), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519)⟩,⟨powerIntervalFromScaled (1913718290400421807/1000000000000000000:ℚ) (25917714578346,25954645440253), powerIntervalFromScaled (1967504897595927839/1000000000000000000:ℚ) (26993528902074,27033636567652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41473755219215,41751655893909), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016)⟩,⟨powerIntervalFromScaled (1910678184475921807/1000000000000000000:ℚ) (25857324997494,25894079492828), powerIntervalFromScaled (1965450540445627839/1000000000000000000:ℚ) (26952183265557,26992167635623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46801321186656,47141659313337), powerIntervalFromScaled (26469/12800:ℚ) (46997386958495,47340080009913)⟩,⟨powerIntervalFromScaled (2443434781220021807/1000000000000000000:ℚ) (37094499353553,37167275669933), powerIntervalFromScaled (2506719551435327839/1000000000000000000:ℚ) (38512681817356,38590405240333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519), powerIntervalFromScaled (15784374601/8061952000:ℚ) (41831811757932,42113811239216)⟩,⟨powerIntervalFromScaled (1920763344445950259/1000000000000000000:ℚ) (26057831969697,26095172853579), powerIntervalFromScaled (987385382239462801/500000000000000000:ℚ) (27139922293365,27180467276480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41821634387195,42103517162780)⟩,⟨powerIntervalFromScaled (1918732239271250259/1000000000000000000:ℚ) (26017411125999,26054633611169), powerIntervalFromScaled (986870678417662801/500000000000000000:ℚ) (27119166359823,27159649267031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46997386958495,47340080009913), powerIntervalFromScaled (265209/128000:ℚ) (47193887632321,47538944731305)⟩,⟨powerIntervalFromScaled (2453720724575250259/1000000000000000000:ℚ) (37323847582349,37397418509912), powerIntervalFromScaled (1258642056843912801/500000000000000000:ℚ) (38751074276032,38829637066401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (41831811757932,42113811239216), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (963900587896487231/500000000000000000:ℚ) (26198045700920,26235798019678), powerIntervalFromScaled (7928118308426501/4000000000000000:ℚ) (27286425102416,27327408915455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41821634387195,42103517162780), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (963391719359637231/500000000000000000:ℚ) (26177754649705,26215447357818), powerIntervalFromScaled (7928118308426501/4000000000000000:ℚ) (27286425102416,27327408915455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (47193887632321,47538944731305), powerIntervalFromScaled (519/250:ℚ) (47390823318895,47738253599300)⟩,⟨powerIntervalFromScaled (1232004381615937231/500000000000000000:ℚ) (37553692372233,37628061752725), powerIntervalFromScaled (10111404632121701/4000000000000000:ℚ) (38989990886092,39069397097122)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T0Pack4Fast.wy smallRowParametersB3T0Pack4Fast.wz smallRowParametersB3T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5063136273129/8000000000000:ℚ),(4490424273129/8000000000000:ℚ),(197723/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516), powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689)⟩,⟨powerIntervalFromScaled (90567166345930311/200000000000000000:ℚ) (3121839963611,3127270510961), powerIntervalFromScaled (43699730349245399/62500000000000000:ℚ) (5910720204884,5915362018785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753)⟩,⟨powerIntervalFromScaled (79576085664650311/200000000000000000:ℚ) (2581326788408,2586551146779), powerIntervalFromScaled (41616352599845399/62500000000000000:ℚ) (5501304524075,5506214866722)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689), powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067)⟩,⟨powerIntervalFromScaled (153265713463101073/250000000000000000:ℚ) (4872390558258,4877623503945), powerIntervalFromScaled (367750871614757383/500000000000000000:ℚ) (6367177380161,6371470020361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299)⟩,⟨powerIntervalFromScaled (142049767582301073/250000000000000000:ℚ) (4357551679272,4362959032739), powerIntervalFromScaled (347555888623807383/500000000000000000:ℚ) (5860057788826,5864735186873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411)⟩,⟨powerIntervalFromScaled (137091405929501073/250000000000000000:ℚ) (4135880464841,4141335533076), powerIntervalFromScaled (340454655649257383/500000000000000000:ℚ) (5684960212153,5689755526607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (40696543591147457/62500000000000000:ℚ) (5323560083650,5328573042659), powerIntervalFromScaled (772684082306712221/1000000000000000000:ℚ) (6845745172943,6849619321775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (37735280132447457/62500000000000000:ℚ) (4764183511409,4769460156207), powerIntervalFromScaled (728052701541912221/1000000000000000000:ℚ) (6272642345460,6277011429817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (36087872567766207/62500000000000000:ℚ) (4461702775291,4467081844246), powerIntervalFromScaled (708299846050412221/1000000000000000000:ℚ) (6024160849543,6028720644141)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437)⟩,⟨powerIntervalFromScaled (27945369769153313/40000000000000000:ℚ) (5903747056333,5908393806590), powerIntervalFromScaled (380351606803762207/500000000000000000:ℚ) (6690333439783,6694349137967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930)⟩,⟨powerIntervalFromScaled (24826278375181313/40000000000000000:ℚ) (4961338665034,4966533000004), powerIntervalFromScaled (343605137912962207/500000000000000000:ℚ) (5762433281022,5767177400579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306)⟩,⟨powerIntervalFromScaled (703475091725403277/1000000000000000000:ℚ) (5963957103176,5968560826710), powerIntervalFromScaled (765420139329089741/1000000000000000000:ℚ) (6751383666504,6755344395340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342)⟩,⟨powerIntervalFromScaled (621456166321803277/1000000000000000000:ℚ) (4970729462002,4975919580970), powerIntervalFromScaled (687650067708889741/1000000000000000000:ℚ) (5767853208048,5772593687665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377)⟩,⟨powerIntervalFromScaled (351809402989340123/500000000000000000:ℚ) (5965747590244,5970350020347), powerIntervalFromScaled (765458327146735819/1000000000000000000:ℚ) (6751878646405,6755838926188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (327885150885790123/500000000000000000:ℚ) (5379224872772,5384206633740), powerIntervalFromScaled (717427359244935819/1000000000000000000:ℚ) (6138581761305,6143055599552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879)⟩,⟨powerIntervalFromScaled (308880467014240123/500000000000000000:ℚ) (4927357521370,4932566890173), powerIntervalFromScaled (683605377477135819/1000000000000000000:ℚ) (5718068492934,5722842120641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377), powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649)⟩,⟨powerIntervalFromScaled (349533404309362803/500000000000000000:ℚ) (5909119309626,5913762257901), powerIntervalFromScaled (760819444813027763/1000000000000000000:ℚ) (6691835666787,6695850022314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (325987685669562803/500000000000000000:ℚ) (5333542827953,5338550255653), powerIntervalFromScaled (713054809741627763/1000000000000000000:ℚ) (6083682421863,6088197902861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805)⟩,⟨powerIntervalFromScaled (304788978751562803/500000000000000000:ℚ) (4831745176196,4836994961280), powerIntervalFromScaled (675084110383227763/1000000000000000000:ℚ) (5613635597194,5618476651419)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645)⟩,⟨powerIntervalFromScaled (344911499802428549/500000000000000000:ℚ) (5794655961119,5799378328853), powerIntervalFromScaled (1503016379358099/2000000000000000:ℚ) (6571834786066,6575954801244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (321978271680078549/500000000000000000:ℚ) (5237425477539,5242484996781), powerIntervalFromScaled (1408945330657299/2000000000000000:ℚ) (5976389073835,5980983800099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628)⟩,⟨powerIntervalFromScaled (298457986803278549/500000000000000000:ℚ) (4684984202927,4690290512039), powerIntervalFromScaled (1324193307051299/2000000000000000:ℚ) (5455655381360,5460592907410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645), powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787)⟩,⟨powerIntervalFromScaled (168973460420642389/250000000000000000:ℚ) (5623532840116,5628367627742), powerIntervalFromScaled (737532406322539759/1000000000000000000:ℚ) (6393026579267,6397297951101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (157931591490267389/250000000000000000:ℚ) (5091909167100,5097042524958), powerIntervalFromScaled (691695843646639759/1000000000000000000:ℚ) (5817789011064,5822495597966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917)⟩,⟨powerIntervalFromScaled (144946476667392389/250000000000000000:ℚ) (4488752997039,4494124122845), powerIntervalFromScaled (644656074588739759/1000000000000000000:ℚ) (5245788126121,5250843217011)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (735543565490034721/1000000000000000000:ℚ) (6367709416475,6372001620499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (575663278947210653/1000000000000000000:ℚ) (4441928784674,4447313505373), powerIntervalFromScaled (691382409003934721/1000000000000000000:ℚ) (5813915468537,5818624707461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449)⟩,⟨powerIntervalFromScaled (513146668917110653/1000000000000000000:ℚ) (3751497541387,3756992710014), powerIntervalFromScaled (639418665891434721/1000000000000000000:ℚ) (5183280410789,5188368118448)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (355684177657262769/500000000000000000:ℚ) (6062550369353,6067081682998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (336005834800762769/500000000000000000:ℚ) (5576132254104,5580996817553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (304706295026112769/500000000000000000:ℚ) (4829819151397,4835069721805)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4186984736637/10000000000000:ℚ) (2782212435486,2787531466297)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087)⟩,⟨powerIntervalFromScaled (81546624976178549/500000000000000000:ℚ) (696125630195,698900611005), powerIntervalFromScaled (604473397067434721/1000000000000000000:ℚ) (4772405927485,4777679379407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939)⟩,⟨powerIntervalFromScaled (45186843003578549/500000000000000000:ℚ) (292361961666,293907827698), powerIntervalFromScaled (481490987752634721/1000000000000000000:ℚ) (3416398486136,3421880778284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969)⟩,⟨powerIntervalFromScaled (137977288824628549/500000000000000000:ℚ) (1507717741674,1511982494040), powerIntervalFromScaled (710527445255634721/1000000000000000000:ℚ) (6052022159191,6056561319838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (16001043608349313/40000000000000000:ℚ) (2601808457025,2607043507523), powerIntervalFromScaled (924372061342927763/1000000000000000000:ℚ) (8908661336391,8910198441237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (11117237808437313/40000000000000000:ℚ) (1523612118237,1527897908416), powerIntervalFromScaled (742532571393627763/1000000000000000000:ℚ) (6456818292068,6461036511134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607)⟩,⟨powerIntervalFromScaled (20211336599365313/40000000000000000:ℚ) (3667326848735,3672823150076), powerIntervalFromScaled (1018445555411727763/1000000000000000000:ℚ) (10271812366232,10272224254284)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415)⟩,⟨powerIntervalFromScaled (45218945003884957/62500000000000000:ℚ) (6215126746021,6219541301520), powerIntervalFromScaled (1022976667776812221/1000000000000000000:ℚ) (10338936829329,10339452103261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545)⟩,⟨powerIntervalFromScaled (51049085449947457/62500000000000000:ℚ) (7427524189674,7430822658638), powerIntervalFromScaled (1109366670789812221/1000000000000000000:ℚ) (11644966712515,11647618549619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415), powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938)⟩,⟨powerIntervalFromScaled (213644200660826073/250000000000000000:ℚ) (7937968343106,7940705515797), powerIntervalFromScaled (588363748758107383/500000000000000000:ℚ) (12697026456992,12701560370442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (160424724829626073/250000000000000000:ℚ) (5210465240031,5215538899966), powerIntervalFromScaled (463413144213907383/500000000000000000:ℚ) (8943440215260,8944931288103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457)⟩,⟨powerIntervalFromScaled (235050970480851073/250000000000000000:ℚ) (9133773290105,9135008894383), powerIntervalFromScaled (627144949334057383/500000000000000000:ℚ) (13943707482937,13950640055979)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27382764650185,27512571091165)⟩,⟨powerIntervalFromScaled (258563533274743119/250000000000000000:ℚ) (10506605740837,10507382102223), powerIntervalFromScaled (75694720880689149/62500000000000000:ℚ) (13245163948149,13250730918681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395)⟩,⟨powerIntervalFromScaled (196646735326593119/250000000000000000:ℚ) (7027511029629,7031212956951), powerIntervalFromScaled (58921490963376649/62500000000000000:ℚ) (9170055798012,9171242028363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782)⟩,⟨powerIntervalFromScaled (277775078370893119/250000000000000000:ℚ) (11671678140404,11674376053424), powerIntervalFromScaled (80239481665795399/62500000000000000:ℚ) (14428221985040,14436132710378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27382764650185,27512571091165), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347)⟩,⟨powerIntervalFromScaled (1102917534125305591/1000000000000000000:ℚ) (11545771732165,11548253267587), powerIntervalFromScaled (1286110754980109101/1000000000000000000:ℚ) (14465819069107,14473806726429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (836997536781005591/1000000000000000000:ℚ) (7699179627465,7702185670238), powerIntervalFromScaled (998682348328309101/1000000000000000000:ℚ) (9980643315623,9980672186018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571)⟩,⟨powerIntervalFromScaled (1174948024644205591/1000000000000000000:ℚ) (12668863396094,12673345176151), powerIntervalFromScaled (1353690672302509101/1000000000000000000:ℚ) (15594703318795,15605067467674)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901)⟩,⟨powerIntervalFromScaled (585874737475415411/500000000000000000:ℚ) (12618291234064,12622679634183), powerIntervalFromScaled (1361323567359408923/1000000000000000000:ℚ) (15723894851276,15734538951490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (443501008143865411/500000000000000000:ℚ) (8384478699577,8386684610941), powerIntervalFromScaled (1054250129563508923/1000000000000000000:ℚ) (10806000938923,10807253431723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034)⟩,⟨powerIntervalFromScaled (619339596372615411/500000000000000000:ℚ) (13689814198027,13696244221312), powerIntervalFromScaled (1423475934272708923/1000000000000000000:ℚ) (16788390721089,16801400914436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779)⟩,⟨powerIntervalFromScaled (248148467288390311/200000000000000000:ℚ) (13723283988239,13729779859878), powerIntervalFromScaled (179593122811494063/125000000000000000:ℚ) (17018512577022,17032047794559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (187318179788850311/200000000000000000:ℚ) (9082242519722,9083547878530), powerIntervalFromScaled (138679525793756563/125000000000000000:ℚ) (11646037719567,11648691402341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755)⟩,⟨powerIntervalFromScaled (260457008290330311/200000000000000000:ℚ) (14733536761637,14742076439449), powerIntervalFromScaled (186647157973694063/125000000000000000:ℚ) (18008262846529,18024108576937)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093)⟩,⟨powerIntervalFromScaled (163736115417734407/125000000000000000:ℚ) (14859935766566,14868738613921), powerIntervalFromScaled (756183260797303021/500000000000000000:ℚ) (18348854207440,18365514116386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (123219395660684407/125000000000000000:ℚ) (9791376222211,9791684417758), powerIntervalFromScaled (582115067478953021/500000000000000000:ℚ) (12499657285383,12503827825200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777)⟩,⟨powerIntervalFromScaled (170719655572859407/125000000000000000:ℚ) (15799093299288,15809901083813), powerIntervalFromScaled (781392484631503021/500000000000000000:ℚ) (19253351530568,19272219164300)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32962021041589,33147121645878)⟩,⟨powerIntervalFromScaled (1408541960995029873/1000000000000000000:ℚ) (16530591066432,16543018705791), powerIntervalFromScaled (15221159468061551/10000000000000000:ℚ) (18522674177764,18539753263731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1063845752445829873/1000000000000000000:ℚ) (10950621981991,10952108938484), powerIntervalFromScaled (11633430491206551/10000000000000000:ℚ) (12485685128394,12489830120341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897)⟩,⟨powerIntervalFromScaled (1458447421676129873/1000000000000000000:ℚ) (17397035604540,17411444539027), powerIntervalFromScaled (15694169503080551/10000000000000000:ℚ) (19373355701048,19392521096750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32962021041589,33147121645878), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212)⟩,⟨powerIntervalFromScaled (45121461929166283/31250000000000000:ℚ) (17142783372749,17156604057842), powerIntervalFromScaled (1559397461076139621/1000000000000000000:ℚ) (19192147044768,19210863245315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (34021601558803783/31250000000000000:ℚ) (11327913770055,11330025774314), powerIntervalFromScaled (1189839264369539621/1000000000000000000:ℚ) (12905154292825,12910076364636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963)⟩,⟨powerIntervalFromScaled (23292223349550329/15625000000000000:ℚ) (17964482631271,17980224402169), powerIntervalFromScaled (1603507140351239621/1000000000000000000:ℚ) (19993941665413,20014664527314)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721)⟩,⟨powerIntervalFromScaled (369816884061813689/250000000000000000:ℚ) (17762652252586,17777916835524), powerIntervalFromScaled (1596723297265288921/1000000000000000000:ℚ) (19869950891498,19890360240262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (278356748402638689/250000000000000000:ℚ) (11707557521240,11710317468502), powerIntervalFromScaled (1216230778257888921/1000000000000000000:ℚ) (13327328037273,13333052823492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069)⟩,⟨powerIntervalFromScaled (380730144449338689/250000000000000000:ℚ) (18537043034468,18554156881489), powerIntervalFromScaled (1637567627800088921/1000000000000000000:ℚ) (20620175119499,20642498891447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517)⟩,⟨powerIntervalFromScaled (94667715131191433/62500000000000000:ℚ) (18390114688198,18406873876696), powerIntervalFromScaled (408523143423651091/250000000000000000:ℚ) (20556001714013,20578160106461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (71128249197603933/62500000000000000:ℚ) (12089436934953,12092867244745), powerIntervalFromScaled (310629118991376091/250000000000000000:ℚ) (13752086152778,13758638787610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745)⟩,⟨powerIntervalFromScaled (97193834867572683/62500000000000000:ℚ) (19114615659642,19133140450854), powerIntervalFromScaled (417899347004351091/250000000000000000:ℚ) (21251951976185,21275919720454)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396)⟩,⟨powerIntervalFromScaled (775066868198068809/500000000000000000:ℚ) (19025090150955,19043394508265), powerIntervalFromScaled (1671504430812367079/1000000000000000000:ℚ) (21250217930916,21274181124033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (581282627801368809/500000000000000000:ℚ) (12473438489336,12477561107756), powerIntervalFromScaled (1268695266923267079/1000000000000000000:ℚ) (14179311144747,14186716264107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837)⟩,⟨powerIntervalFromScaled (793621870736068809/500000000000000000:ℚ) (19697101633878,19717075866764), powerIntervalFromScaled (1705595419956467079/1000000000000000000:ℚ) (21889170396420,21914824794461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396), powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985)⟩,⟨powerIntervalFromScaled (317123535001289451/200000000000000000:ℚ) (19667500463220,19687400408132), powerIntervalFromScaled (854479015148875553/500000000000000000:ℚ) (21952520252858,21978343864923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (237393168943509451/200000000000000000:ℚ) (12859451302698,12864287704767), powerIntervalFromScaled (647383041938725553/500000000000000000:ℚ) (14608888102241,14617169845880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367)⟩,⟨powerIntervalFromScaled (323869371105909451/200000000000000000:ℚ) (20284404256604,20305866059156), powerIntervalFromScaled (869780372617975553/500000000000000000:ℚ) (22531730684410,22559114037664)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881)⟩,⟨powerIntervalFromScaled (405283632954406097/250000000000000000:ℚ) (20317269670903,20338815477808), powerIntervalFromScaled (1746452554215623051/1000000000000000000:ℚ) (22662831561891,22690571072301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (302813205056606097/250000000000000000:ℚ) (13247367005587,13252938197675), powerIntervalFromScaled (1320727882004523051/1000000000000000000:ℚ) (15040704576996,15049886590705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371)⟩,⟨powerIntervalFromScaled (412852461588356097/250000000000000000:ℚ) (20876428897991,20899416029848), powerIntervalFromScaled (1773492407264623051/1000000000000000000:ℚ) (23179535189968,23208689420712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743)⟩,⟨powerIntervalFromScaled (33133671960700879/20000000000000000:ℚ) (20974323925638,20997565724634), powerIntervalFromScaled (1783987204216711177/1000000000000000000:ℚ) (23381076799673,23410787548826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (24708505340992879/20000000000000000:ℚ) (13637079622493,13643406144802), powerIntervalFromScaled (1346579638073811177/1000000000000000000:ℚ) (15474650471287,15484755909156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719)⟩,⟨powerIntervalFromScaled (33668637577128879/20000000000000000:ℚ) (21473082904333,21497632757949), powerIntervalFromScaled (1807389470414311177/1000000000000000000:ℚ) (23832488217409,23863454869647)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38032455061508,38271729653040)⟩,⟨powerIntervalFromScaled (1709299689142161289/1000000000000000000:ℚ) (21958960192793,21984801021964), powerIntervalFromScaled (1785999919748933171/1000000000000000000:ℚ) (23419792354603,23449610308246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1276517796231561289/1000000000000000000:ℚ) (14307776316692,14315441573667), powerIntervalFromScaled (1342694523851533171/1000000000000000000:ℚ) (15409184523143,15419149470775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850)⟩,⟨powerIntervalFromScaled (1732447643497461289/1000000000000000000:ℚ) (22396674513735,22423692160604), powerIntervalFromScaled (1807555328129933171/1000000000000000000:ℚ) (23835697282341,23866672908924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38032455061508,38271729653040), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367)⟩,⟨powerIntervalFromScaled (53977047158852343/31250000000000000:ℚ) (22298444505763,22325196931044), powerIntervalFromScaled (902313086074257423/500000000000000000:ℚ) (23779043341743,23809860627467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (1258463543330249/976562500000000:ℚ) (14508020599804,14516094785205), powerIntervalFromScaled (677692660510757423/500000000000000000:ℚ) (15623356986794,15633783088748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909)⟩,⟨powerIntervalFromScaled (6830413190211621/3906250000000000:ℚ) (22703460297144,22731310413306), powerIntervalFromScaled (912157995301357423/500000000000000000:ℚ) (24160696002829,24192583847881)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862)⟩,⟨powerIntervalFromScaled (1745239135949100867/1000000000000000000:ℚ) (22639731493421,22667408165976), powerIntervalFromScaled (1823261871419003821/1000000000000000000:ℚ) (24140214759065,24172044922148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1300786535955200867/1000000000000000000:ℚ) (14708667758640,14717155848685), powerIntervalFromScaled (1368047912025003821/1000000000000000000:ℚ) (15837989454347,15848882114665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186)⟩,⟨powerIntervalFromScaled (1764713347305300867/1000000000000000000:ℚ) (23011369942625,23040061827114), powerIntervalFromScaled (1841067351051403821/1000000000000000000:ℚ) (24486911476062,24519721546660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862), powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734)⟩,⟨powerIntervalFromScaled (55100640197534551/31250000000000000:ℚ) (22982812606979,23011426159809), powerIntervalFromScaled (920953462746478937/500000000000000000:ℚ) (24503297956573,24536154525087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41027415328678301/31250000000000000:ℚ) (14909705307340,14918612220346), powerIntervalFromScaled (690341088675828937/500000000000000000:ℚ) (16053069034051,16064433596784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855)⟩,⟨powerIntervalFromScaled (13912736379921919/7812500000000000:ℚ) (23320392497345,23349935403371), powerIntervalFromScaled (928904650352528937/500000000000000000:ℚ) (24814332464570,24848074721238)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304)⟩,⟨powerIntervalFromScaled (356241895546101667/200000000000000000:ℚ) (23327679405660,23357242453619), powerIntervalFromScaled (1860561243350135229/1000000000000000000:ℚ) (24868284391228,24902180876040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (264987764929461667/200000000000000000:ℚ) (15111120885864,15120451482415), powerIntervalFromScaled (1393287998655035229/1000000000000000000:ℚ) (16268582959215,16280424708579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002)⟩,⟨powerIntervalFromScaled (359387281398361667/200000000000000000:ℚ) (23630517112902,23660920247925), powerIntervalFromScaled (1874541731919935229/1000000000000000000:ℚ) (25142947834847,25177632191620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026)⟩,⟨powerIntervalFromScaled (8996030143201027/5000000000000000:ℚ) (23674323554077,23704848693888), powerIntervalFromScaled (1879224734996251373/1000000000000000000:ℚ) (25235165624359,25270115519134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6684855159867027/5000000000000000:ℚ) (15312902257365,15322661340478), powerIntervalFromScaled (1405865258731951373/1000000000000000000:ℚ) (16484518585637,16496842746163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643)⟩,⟨powerIntervalFromScaled (9065158508598027/5000000000000000:ℚ) (23941733043142,23973005568951), powerIntervalFromScaled (1891264538157951373/1000000000000000000:ℚ) (25472746555193,25508382879681)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526)⟩,⟨powerIntervalFromScaled (908605029213930787/500000000000000000:ℚ) (24022736819718,24054236629994), powerIntervalFromScaled (47447432786153239/25000000000000000:ℚ) (25603933319239,25639950100446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (674486903573730787/500000000000000000:ℚ) (15515037305650,15525229620945), powerIntervalFromScaled (35460346037583239/25000000000000000:ℚ) (16700863389136,16713675125826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752)⟩,⟨powerIntervalFromScaled (914558022565230787/500000000000000000:ℚ) (24254029642065,24286180674861), powerIntervalFromScaled (47699440349218239/25000000000000000:ℚ) (25803717693677,25840315807127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625)⟩,⟨powerIntervalFromScaled (1835221487369413659/1000000000000000000:ℚ) (24372911070517,24405398111775), powerIntervalFromScaled (239572360588001357/125000000000000000:ℚ) (25974579238680,26011676365595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1360947045825613659/1000000000000000000:ℚ) (15717514032736,15728144268602), powerIntervalFromScaled (178866703999288857/125000000000000000:ℚ) (16917604963142,16930909381623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279)⟩,⟨powerIntervalFromScaled (1845189342512013659/1000000000000000000:ℚ) (24567396361783,24600434972259), powerIntervalFromScaled (240585106871176357/125000000000000000:ℚ) (26135850416112,26173420093474)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374)⟩,⟨powerIntervalFromScaled (926620118311399891/500000000000000000:ℚ) (24724838272496,24758325087184), powerIntervalFromScaled (1935269367746304643/1000000000000000000:ℚ) (26347095242747,26385286157457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (686445322325449891/500000000000000000:ℚ) (15920320556462,15931393344232), powerIntervalFromScaled (1443424516315404643/1000000000000000000:ℚ) (17134731016379,17148533163061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176)⟩,⟨powerIntervalFromScaled (930625750053049891/500000000000000000:ℚ) (24881822750559,24915757963979), powerIntervalFromScaled (1941374157826504643/1000000000000000000:ℚ) (26469133984125,26507684954116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081)⟩,⟨powerIntervalFromScaled (1871266228212390817/1000000000000000000:ℚ) (25078510487504,25113009600013), powerIntervalFromScaled (1953968674504215737/1000000000000000000:ℚ) (26721473286529,26760771413940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1384804501237390817/1000000000000000000:ℚ) (16123445108214,16134965022329), powerIntervalFromScaled (1455886381644515737/1000000000000000000:ℚ) (17352229370625,17366534232857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415)⟩,⟨powerIntervalFromScaled (1877302425091790817/1000000000000000000:ℚ) (25197298450880,25232139247160), powerIntervalFromScaled (1958057420237615737/1000000000000000000:ℚ) (26803557753265,26843099698436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341)⟩,⟨powerIntervalFromScaled (1889299385013521807/1000000000000000000:ℚ) (25433919871010,25469443787701), powerIntervalFromScaled (986338359923335753/500000000000000000:ℚ) (27097705417987,27138124165833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1396688514153321807/1000000000000000000:ℚ) (16326876030690,16338847588876), powerIntervalFromScaled (734159558104435753/500000000000000000:ℚ) (17570087958537,17584900464765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016)⟩,⟨powerIntervalFromScaled (1893342025569521807/1000000000000000000:ℚ) (25513813197605,25549568511398), powerIntervalFromScaled (987365270457085753/500000000000000000:ℚ) (27139111171188,27179653727989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (953669815368587231/500000000000000000:ℚ) (25791058669975,25827619879200), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (704271291452637231/500000000000000000:ℚ) (16530601775761,16543029439194), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (954685105272637231/500000000000000000:ℚ) (25831356816161,25868035536934), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355)⟩,⟨powerIntervalFromScaled (64928509192610311/200000000000000000:ℚ) (1914336659526,1919067358579), powerIntervalFromScaled (38277921788257899/62500000000000000:ℚ) (4865196826430,4870432789456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (493767833770,500757921713), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753)⟩,⟨powerIntervalFromScaled (79576085664650311/200000000000000000:ℚ) (2581326788408,2586551146779), powerIntervalFromScaled (41616352599845399/62500000000000000:ℚ) (5501304524075,5506214866722)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854)⟩,⟨powerIntervalFromScaled (116604915093426073/250000000000000000:ℚ) (3260416042214,3265875875678), powerIntervalFromScaled (303985586199657383/500000000000000000:ℚ) (4813041440035,4818298802918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299)⟩,⟨powerIntervalFromScaled (142049767582301073/250000000000000000:ℚ) (4357551679272,4362959032739), powerIntervalFromScaled (347555888623807383/500000000000000000:ℚ) (5860057788826,5864735186873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1175866693239,1187687566753), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411)⟩,⟨powerIntervalFromScaled (137091405929501073/250000000000000000:ℚ) (4135880464841,4141335533076), powerIntervalFromScaled (340454655649257383/500000000000000000:ℚ) (5684960212153,5689755526607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (30468153600178707/62500000000000000:ℚ) (3479135467071,3484623765605), powerIntervalFromScaled (626580301769812221/1000000000000000000:ℚ) (5031073382092,5036235780124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (37735280132447457/62500000000000000:ℚ) (4764183511409,4769460156207), powerIntervalFromScaled (728052701541912221/1000000000000000000:ℚ) (6272642345460,6277011429817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1635400848849,1649297011411), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (36087872567766207/62500000000000000:ℚ) (4461702775291,4467081844246), powerIntervalFromScaled (708299846050412221/1000000000000000000:ℚ) (6024160849543,6028720644141)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907)⟩,⟨powerIntervalFromScaled (21081860459273313/40000000000000000:ℚ) (3901769346195,3907255522567), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930)⟩,⟨powerIntervalFromScaled (24826278375181313/40000000000000000:ℚ) (4961338665034,4966533000004), powerIntervalFromScaled (343605137912962207/500000000000000000:ℚ) (5762433281022,5767177400579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785)⟩,⟨powerIntervalFromScaled (524350010177503277/1000000000000000000:ℚ) (3872470154130,3877958772432), powerIntervalFromScaled (594137663648289741/1000000000000000000:ℚ) (4652975711806,4658293444717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2477826619140,2494033935930), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342)⟩,⟨powerIntervalFromScaled (621456166321803277/1000000000000000000:ℚ) (4970729462002,4975919580970), powerIntervalFromScaled (687650067708889741/1000000000000000000:ℚ) (5767853208048,5772593687665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427)⟩,⟨powerIntervalFromScaled (258681196486840123/500000000000000000:ℚ) (3796874520977,3802367905179), powerIntervalFromScaled (586551118354335819/1000000000000000000:ℚ) (4565930314750,4571277445492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (327885150885790123/500000000000000000:ℚ) (5379224872772,5384206633740), powerIntervalFromScaled (717427359244935819/1000000000000000000:ℚ) (6138581761305,6143055599552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2800227932448,2816933482342), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879)⟩,⟨powerIntervalFromScaled (308880467014240123/500000000000000000:ℚ) (4927357521370,4932566890173), powerIntervalFromScaled (683605377477135819/1000000000000000000:ℚ) (5718068492934,5722842120641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489)⟩,⟨powerIntervalFromScaled (253047076567362803/500000000000000000:ℚ) (3675976994334,3681473311126), powerIntervalFromScaled (574690209324627763/1000000000000000000:ℚ) (4430899704293,4436287520254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (325987685669562803/500000000000000000:ℚ) (5333542827953,5338550255653), powerIntervalFromScaled (713054809741627763/1000000000000000000:ℚ) (6083682421863,6088197902861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3143713271678,3160758583879), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805)⟩,⟨powerIntervalFromScaled (304788978751562803/500000000000000000:ℚ) (4831745176196,4836994961280), powerIntervalFromScaled (675084110383227763/1000000000000000000:ℚ) (5613635597194,5618476651419)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616)⟩,⟨powerIntervalFromScaled (245278786003878549/500000000000000000:ℚ) (3511349133711,3516839858086), powerIntervalFromScaled (1117138860290699/2000000000000000:ℚ) (4249462957900,4254895734794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (321978271680078549/500000000000000000:ℚ) (5237425477539,5242484996781), powerIntervalFromScaled (1408945330657299/2000000000000000:ℚ) (5976389073835,5980983800099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3508442903527,3525656901805), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628)⟩,⟨powerIntervalFromScaled (298457986803278549/500000000000000000:ℚ) (4684984202927,4690290512039), powerIntervalFromScaled (1324193307051299/2000000000000000:ℚ) (5455655381360,5460592907410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574)⟩,⟨powerIntervalFromScaled (117691723500967389/250000000000000000:ℚ) (3305168973193,3310636367308), powerIntervalFromScaled (538205683217339759/1000000000000000000:ℚ) (4023767862457,4029240367448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (157931591490267389/250000000000000000:ℚ) (5091909167100,5097042524958), powerIntervalFromScaled (691695843646639759/1000000000000000000:ℚ) (5817789011064,5822495597966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3894569991673,3911769478628), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917)⟩,⟨powerIntervalFromScaled (144946476667392389/250000000000000000:ℚ) (4488752997039,4494124122845), powerIntervalFromScaled (644656074588739759/1000000000000000000:ℚ) (5245788126121,5250843217011)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (530258855119034721/1000000000000000000:ℚ) (3936765445147,3942248274551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (575663278947210653/1000000000000000000:ℚ) (4441928784674,4447313505373), powerIntervalFromScaled (691382409003934721/1000000000000000000:ℚ) (5813915468537,5818624707461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4302241244673,4319231344917), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449)⟩,⟨powerIntervalFromScaled (513146668917110653/1000000000000000000:ℚ) (3751497541387,3756992710014), powerIntervalFromScaled (639418665891434721/1000000000000000000:ℚ) (5183280410789,5188368118448)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247744257793062769/500000000000000000:ℚ) (3563336823925,3568830534292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (336005834800762769/500000000000000000:ℚ) (5576132254104,5580996817553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5182774099480,5198716093449), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (304706295026112769/500000000000000000:ℚ) (4829819151397,4835069721805)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1342323191681/2500000000000:ℚ) (4009752754462,4015227113949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4186984736637/10000000000000:ℚ) (2782212435486,2787531466297)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652)⟩,⟨powerIntervalFromScaled (196686484949878549/500000000000000000:ℚ) (2538469165267,2543670362790), powerIntervalFromScaled (819838846723934721/1000000000000000000:ℚ) (7468363328349,7471618768925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939)⟩,⟨powerIntervalFromScaled (45186843003578549/500000000000000000:ℚ) (292361961666,293907827698), powerIntervalFromScaled (481490987752634721/1000000000000000000:ℚ) (3416398486136,3421880778284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15432416561799,15463884736637), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969)⟩,⟨powerIntervalFromScaled (137977288824628549/500000000000000000:ℚ) (1507717741674,1511982494040), powerIntervalFromScaled (710527445255634721/1000000000000000000:ℚ) (6052022159191,6056561319838)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226)⟩,⟨powerIntervalFromScaled (338760638923490123/500000000000000000:ℚ) (5643441624363,5648263727748), powerIntervalFromScaled (922863153673627763/1000000000000000000:ℚ) (8887300092204,8888865369680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673)⟩,⟨powerIntervalFromScaled (170853692327390123/500000000000000000:ℚ) (2064014536032,2068882581507), powerIntervalFromScaled (567690124418327763/1000000000000000000:ℚ) (4351817291584,4357226095237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18906030620116,18962646548969), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20783579044032,20855085865518)⟩,⟨powerIntervalFromScaled (284529927213990123/500000000000000000:ℚ) (4367255781695,4372660655413), powerIntervalFromScaled (819584024102827763/1000000000000000000:ℚ) (7464952436356,7468211483443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679)⟩,⟨powerIntervalFromScaled (31818825973185313/40000000000000000:ℚ) (7144450573771,7148037983432), powerIntervalFromScaled (1060606604890789741/1000000000000000000:ℚ) (10901734519044,10903141895884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (17724301111745313/40000000000000000:ℚ) (3023785446038,3029189744161), powerIntervalFromScaled (688509863465489741/1000000000000000000:ℚ) (5778453898720,5783187237116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20783579044032,20855085865518), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607)⟩,⟨powerIntervalFromScaled (27721530295029313/40000000000000000:ℚ) (5834388383217,5839083561813), powerIntervalFromScaled (964422847483589741/1000000000000000000:ℚ) (9481593578291,9482347140155)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738)⟩,⟨powerIntervalFromScaled (57008848193497457/62500000000000000:ℚ) (8735990066794,8737752699628), powerIntervalFromScaled (1197381606109112221/1000000000000000000:ℚ) (13025363852712,13030512411308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22755689102807,22843701178607), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545)⟩,⟨powerIntervalFromScaled (51049085449947457/62500000000000000:ℚ) (7427524189674,7430822658638), powerIntervalFromScaled (1109366670789812221/1000000000000000000:ℚ) (11644966712515,11647618549619)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774)⟩,⟨powerIntervalFromScaled (107031629101540681/100000000000000000:ℚ) (11048488129486,11050135374414), powerIntervalFromScaled (613730739899907383/500000000000000000:ℚ) (13508288752485,13514363786362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657)⟩,⟨powerIntervalFromScaled (68458790529050681/100000000000000000:ℚ) (5730149410864,5734915053959), powerIntervalFromScaled (414900893194057383/500000000000000000:ℚ) (7602110210222,7605222412360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24822885570643,24929067398545), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25892300047902,26008206177810)⟩,⟨powerIntervalFromScaled (98309288789540681/100000000000000000:ℚ) (9752541771903,9752906609396), powerIntervalFromScaled (571968299201707383/500000000000000000:ℚ) (12181270513817,12184864747814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655)⟩,⟨powerIntervalFromScaled (282475818097551073/250000000000000000:ℚ) (11962636461788,11965842150041), powerIntervalFromScaled (1292672660639209283/1000000000000000000:ℚ) (14574243576225,14582453912720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (183945054114901073/250000000000000000:ℚ) (6370720207795,6375009942248), powerIntervalFromScaled (886446247179109283/1000000000000000000:ℚ) (8376759954326,8378975356273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25892300047902,26008206177810), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457)⟩,⟨powerIntervalFromScaled (261786332412326073/250000000000000000:ℚ) (10699315813330,10700397200897), powerIntervalFromScaled (1213909857419409283/1000000000000000000:ℚ) (13290027975056,13295681023298)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351)⟩,⟨powerIntervalFromScaled (297281324809293119/250000000000000000:ℚ) (12893793545938,12898694299480), powerIntervalFromScaled (84847452763101649/62500000000000000:ℚ) (15660138900546,15670644645331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395)⟩,⟨powerIntervalFromScaled (196646735326593119/250000000000000000:ℚ) (7027511029629,7031212956951), powerIntervalFromScaled (58921490963376649/62500000000000000:ℚ) (9170055798012,9171242028363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26985674521757,27111739180457), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782)⟩,⟨powerIntervalFromScaled (277775078370893119/250000000000000000:ℚ) (11671678140404,11674376053424), powerIntervalFromScaled (80239481665795399/62500000000000000:ℚ) (14428221985040,14436132710378)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682)⟩,⟨powerIntervalFromScaled (79514501471909343/62500000000000000:ℚ) (14237347683388,14244870109770), powerIntervalFromScaled (1366864817113609101/1000000000000000000:ℚ) (15817896378284,15828745175351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523)⟩,⟨powerIntervalFromScaled (53828629065521843/62500000000000000:ℚ) (8029332687538,8031964135060), powerIntervalFromScaled (947746704397709101/1000000000000000000:ℚ) (9241653742462,9242741913870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28103069555374,28239732816782), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28670793432292,28812922826827)⟩,⟨powerIntervalFromScaled (74950534556971843/62500000000000000:ℚ) (13054535020196,13059738791339), powerIntervalFromScaled (1295757714228109101/1000000000000000000:ℚ) (14625307953920,14633623584151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400)⟩,⟨powerIntervalFromScaled (1302142090835005591/1000000000000000000:ℚ) (14731163794477,14739698547136), powerIntervalFromScaled (1398463400064220163/1000000000000000000:ℚ) (16357328235992,16369367730183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (886942821091905591/1000000000000000000:ℚ) (8383656464783,8385863387630), powerIntervalFromScaled (975037129507120163/1000000000000000000:ℚ) (9635333834014,9635868223392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28670793432292,28812922826827), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571)⟩,⟨powerIntervalFromScaled (1231720412336005591/1000000000000000000:ℚ) (13577116065212,13583325269638), powerIntervalFromScaled (1330045453481320163/1000000000000000000:ℚ) (15196655454664,15206167195635)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230)⟩,⟨powerIntervalFromScaled (166494527864971709/125000000000000000:ℚ) (15228699800366,15238279590558), powerIntervalFromScaled (1429972598292308923/1000000000000000000:ℚ) (16900936110064,16914202489683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004)⟩,⟨powerIntervalFromScaled (114065835891934209/125000000000000000:ℚ) (8741410690511,8743166320249), powerIntervalFromScaled (1002232777769708923/1000000000000000000:ℚ) (10032778402733,10032827492395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29244544706877,29392252407571), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29824330672631,29977729560099)⟩,⟨powerIntervalFromScaled (158025482949121709/125000000000000000:ℚ) (14105718206050,14112975086788), powerIntervalFromScaled (1364312668079208923/1000000000000000000:ℚ) (15774579664463,15785334031165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993)⟩,⟨powerIntervalFromScaled (680836588091365411/500000000000000000:ℚ) (15729820325107,15740477303764), powerIntervalFromScaled (730695510227763397/500000000000000000:ℚ) (17448580260096,17463109132177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (469004229054865411/500000000000000000:ℚ) (9102449588562,9103727645926), powerIntervalFromScaled (514666149475213397/500000000000000000:ℚ) (10433324222088,10433985975638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29824330672631,29977729560099), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034)⟩,⟨powerIntervalFromScaled (648328894660315411/500000000000000000:ℚ) (14640216878071,14648563300631), powerIntervalFromScaled (699279051829813397/500000000000000000:ℚ) (16358953599396,16370996722010)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383)⟩,⟨powerIntervalFromScaled (695645868931099953/500000000000000000:ℚ) (16234393161093,16246158921105), powerIntervalFromScaled (186589663756544063/125000000000000000:ℚ) (18000124068207,18015950460374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687)⟩,⟨powerIntervalFromScaled (481693479583399953/500000000000000000:ℚ) (9466631842607,9467406536486), powerIntervalFromScaled (132041797122844063/125000000000000000:ℚ) (10837361727556,10838664818544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30410158564531,30569362222034), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617)⟩,⟨powerIntervalFromScaled (664540550837099953/500000000000000000:ℚ) (15180491064660,15189968517413), powerIntervalFromScaled (179097567409469063/125000000000000000:ℚ) (16949653726414,16963031350343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721)⟩,⟨powerIntervalFromScaled (284162144940870311/200000000000000000:ℚ) (16742289111722,16755194690301), powerIntervalFromScaled (1523950143874182341/1000000000000000000:ℚ) (18555433888094,18572592250516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (197732208868650311/200000000000000000:ℚ) (9833820310806,9834066336985), powerIntervalFromScaled (1083237728438082341/1000000000000000000:ℚ) (11244750978458,11246723570211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31002035560037,31167158268617), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755)⟩,⟨powerIntervalFromScaled (272294548200450311/200000000000000000:ℚ) (15726423088706,15737072683390), powerIntervalFromScaled (1466978785877582341/1000000000000000000:ℚ) (17546559766708,17561317252737)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699)⟩,⟨powerIntervalFromScaled (72511449084734253/50000000000000000:ℚ) (17253381845917,17267457727032), powerIntervalFromScaled (777544115277603021/500000000000000000:ℚ) (19114378905188,19132903112623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057)⟩,⟨powerIntervalFromScaled (50691479765369253/50000000000000000:ℚ) (10203574307178,10203881767500), powerIntervalFromScaled (555020550545503021/500000000000000000:ℚ) (11655355808617,11658025555514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31599968780063,31771125513755), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046)⟩,⟨powerIntervalFromScaled (69691583730239253/50000000000000000:ℚ) (16277898421609,16289760893951), powerIntervalFromScaled (750575842444953021/500000000000000000:ℚ) (18149554515170,18165736839748)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882)⟩,⟨powerIntervalFromScaled (93353919186204019/62500000000000000:ℚ) (18016853925787,18032720075112), powerIntervalFromScaled (778398578645276631/500000000000000000:ℚ) (19145207657457,19163807917940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974)⟩,⟨powerIntervalFromScaled (65813052893479019/62500000000000000:ℚ) (10787337631924,10788560077601), powerIntervalFromScaled (554790360499876631/500000000000000000:ℚ) (11648263676839,11650921196086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32203965289926,32381271711046), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32508239471483,32688664323504)⟩,⟨powerIntervalFromScaled (90017138855097769/62500000000000000:ℚ) (17079887074958,17093563109033), powerIntervalFromScaled (752202041876376631/500000000000000000:ℚ) (18207281752442,18223602073673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093)⟩,⟨powerIntervalFromScaled (188555349524171907/125000000000000000:ℚ) (18279046573862,18295538830900), powerIntervalFromScaled (786072182879261791/500000000000000000:ℚ) (19422776519740,19442064865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (133207490172496907/125000000000000000:ℚ) (10978033095264,10979564815033), powerIntervalFromScaled (561378664560911791/500000000000000000:ℚ) (11851790943204,11854801921825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32508239471483,32688664323504), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777)⟩,⟨powerIntervalFromScaled (182073039215609407/125000000000000000:ℚ) (17364436272926,17378769471188), powerIntervalFromScaled (760656081713461791/500000000000000000:ℚ) (18508324000834,18525368387611)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745)⟩,⟨powerIntervalFromScaled (761598608659352217/500000000000000000:ℚ) (18541983998970,18559109803001), powerIntervalFromScaled (15874670337928551/10000000000000000:ℚ) (19701167589544,19721152031683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923)⟩,⟨powerIntervalFromScaled (539142074790402217/500000000000000000:ℚ) (11169381349871,11171228388950), powerIntervalFromScaled (11359081080106551/10000000000000000:ℚ) (12056035210412,12059406156383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32814032100270,32997604554777), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33121344044221,33308093357544)⟩,⟨powerIntervalFromScaled (736442909405552217/500000000000000000:ℚ) (17650327306055,17665327805088), powerIntervalFromScaled (15382131179727551/10000000000000000:ℚ) (18810805961514,18828585268327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471)⟩,⟨powerIntervalFromScaled (1537925834698229873/1000000000000000000:ℚ) (18805651323672,18823418045215), powerIntervalFromScaled (801382506038178971/500000000000000000:ℚ) (19980365553574,20001054031687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1090881399592029873/1000000000000000000:ℚ) (11361367064253,11363535407243), powerIntervalFromScaled (574516456515778971/500000000000000000:ℚ) (12260980770319,12264718129197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33121344044221,33308093357544), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897)⟩,⟨powerIntervalFromScaled (1489178616071229873/1000000000000000000:ℚ) (17937546873059,17953224762346), powerIntervalFromScaled (777553407109478971/500000000000000000:ℚ) (19114714066269,19133239100130)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139)⟩,⟨powerIntervalFromScaled (194078564274872207/125000000000000000:ℚ) (19070033820672,19088448761649), powerIntervalFromScaled (1618038152968839621/1000000000000000000:ℚ) (20260355248037,20281755631630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355)⟩,⟨powerIntervalFromScaled (137931442699672207/125000000000000000:ℚ) (11553975101354,11556470672364), powerIntervalFromScaled (1162131601190439621/1000000000000000000:ℚ) (12466612106506,12470722261544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33430176167968,33620131680897), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33740529332862,33933720470368)⟩,⟨powerIntervalFromScaled (188182823260859707/125000000000000000:ℚ) (18226081831872,18242447153850), powerIntervalFromScaled (1571993120591739621/1000000000000000000:ℚ) (19420034904488,19439316424964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879)⟩,⟨powerIntervalFromScaled (1530571409358419/976562500000000:ℚ) (19335116909608,19354187303512), powerIntervalFromScaled (1633286310473267881/1000000000000000000:ℚ) (20541121655466,20563241743784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (17437413238150329/15625000000000000:ℚ) (11747190513326,11750019176111), powerIntervalFromScaled (1175204031099967881/1000000000000000000:ℚ) (12672913889201,12677403161466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33740529332862,33933720470368), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963)⟩,⟨powerIntervalFromScaled (5944287542424301/3906250000000000:ℚ) (18515919195576,18532981945702), powerIntervalFromScaled (1588871907081667881/1000000000000000000:ℚ) (19726755219182,19746803938440)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101)⟩,⟨powerIntervalFromScaled (1581955530476541371/1000000000000000000:ℚ) (19600886153899,19620619165960), powerIntervalFromScaled (1648509340203288921/1000000000000000000:ℚ) (20822649901646,20845497423817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545)⟩,⟨powerIntervalFromScaled (1128509989600041371/1000000000000000000:ℚ) (11940998536489,11944166094587), powerIntervalFromScaled (1188250062947688921/1000000000000000000:ℚ) (12879870970428,12884745618916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34052404397003,34248860667963), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34365802215265,34565553212186)⟩,⟨powerIntervalFromScaled (1538003573786841371/1000000000000000000:ℚ) (18807046128479,18824816255290), powerIntervalFromScaled (1605743045211788921/1000000000000000000:ℚ) (20034861903162,20055688486007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515)⟩,⟨powerIntervalFromScaled (399144901585363689/250000000000000000:ℚ) (19867327257730,19887729985089), powerIntervalFromScaled (207963387418938683/125000000000000000:ℚ) (21104925252649,21128507867835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (285249510787613689/250000000000000000:ℚ) (12135384586519,12138896783388), powerIntervalFromScaled (150158694808088683/125000000000000000:ℚ) (13087468379336,13092734601101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34365802215265,34565553212186), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069)⟩,⟨powerIntervalFromScaled (388565089905888689/250000000000000000:ℚ) (19099449942343,19117937347520), powerIntervalFromScaled (202825801000863683/125000000000000000:ℚ) (20344341995358,20365957059280)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151)⟩,⟨powerIntervalFromScaled (201397152805906747/125000000000000000:ℚ) (20134426063131,20155505535005), powerIntervalFromScaled (419719861664501091/250000000000000000:ℚ) (21387933111949,21412258409490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520)⟩,⟨powerIntervalFromScaled (144182310468219247/125000000000000000:ℚ) (12330334253827,12334196772992), powerIntervalFromScaled (303565595223726091/250000000000000000:ℚ) (13295691317722,13301355247996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34680723639321,34883799038069), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199)⟩,⟨powerIntervalFromScaled (196313481808156747/125000000000000000:ℚ) (19393118092747,19412332631186), powerIntervalFromScaled (409865467490701091/250000000000000000:ℚ) (20655182677257,20677596792475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380)⟩,⟨powerIntervalFromScaled (101609265740253933/62500000000000000:ℚ) (20402168547149,20423931725006), powerIntervalFromScaled (423506560595153937/250000000000000000:ℚ) (21671659017647,21696734517217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (72868199286660183/62500000000000000:ℚ) (12525833299115,12530051764311), powerIntervalFromScaled (306807098741303937/250000000000000000:ℚ) (13504525155722,13510592868046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34997169517672,35203599077199), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745)⟩,⟨powerIntervalFromScaled (99171621607266433/62500000000000000:ℚ) (19688038175591,19707989655467), powerIntervalFromScaled (414077326754278937/250000000000000000:ℚ) (20967371269483,20990594958993)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934)⟩,⟨powerIntervalFromScaled (820146284467791349/500000000000000000:ℚ) (20670540819108,20692994596838), powerIntervalFromScaled (1709147348266167079/1000000000000000000:ℚ) (21956088639787,21981921791545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846)⟩,⟨powerIntervalFromScaled (589148018097841349/500000000000000000:ℚ) (12721867649124,12726447624443), powerIntervalFromScaled (1240167466857367079/1000000000000000000:ℚ) (13713955427687,13720432934042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35315140695669,35524954257745), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486)⟩,⟨powerIntervalFromScaled (801487261032541349/500000000000000000:ℚ) (19984197923717,20004896106552), powerIntervalFromScaled (1673148596521367079/1000000000000000000:ℚ) (21280895228504,21304938968127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923)⟩,⟨powerIntervalFromScaled (827405024727118809/500000000000000000:ℚ) (20939529117976,20962680322063), powerIntervalFromScaled (1724242627521151681/1000000000000000000:ℚ) (22241207777742,22267805962480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (595336453196268809/500000000000000000:ℚ) (12918423392534,12923370382578), powerIntervalFromScaled (1253079464179351681/1000000000000000000:ℚ) (13923967828200,13930861079140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35634638015538,35847865504486), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837)⟩,⟨powerIntervalFromScaled (809596736729518809/500000000000000000:ℚ) (20281585203647,20303039804385), powerIntervalFromScaled (1689979617212551681/1000000000000000000:ℚ) (21595742143430,21620616361866)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858)⟩,⟨powerIntervalFromScaled (1669300570435049013/1000000000000000000:ℚ) (21209119809786,21232975199482), powerIntervalFromScaled (869655972392525553/500000000000000000:ℚ) (22527002357699,22554372887002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391)⟩,⟨powerIntervalFromScaled (1203021680268449013/1000000000000000000:ℚ) (13115486776032,13120806226060), powerIntervalFromScaled (632982127969175553/500000000000000000:ℚ) (14134548208256,14141863093042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35955662316409,36172333738837), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875)⟩,⟨powerIntervalFromScaled (1635402691080449013/1000000000000000000:ℚ) (20580188012458,20602408699530), powerIntervalFromScaled (853401124593375553/500000000000000000:ℚ) (21911899732953,21937614811829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666)⟩,⟨powerIntervalFromScaled (336752802038429451/200000000000000000:ℚ) (21479299385166,21503865652666), powerIntervalFromScaled (438588791525685183/250000000000000000:ℚ) (22813458430211,22841608546607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (243068448032449451/200000000000000000:ℚ) (13313044200513,13318741496600), powerIntervalFromScaled (319705428128585183/250000000000000000:ℚ) (14345682571579,14353424918319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36278214434334,36498359878875), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367)⟩,⟨powerIntervalFromScaled (330320413464409451/200000000000000000:ℚ) (20879994474729,20902990870131), powerIntervalFromScaled (430904093468210183/250000000000000000:ℚ) (22229355842370,22255922116296)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711)⟩,⟨powerIntervalFromScaled (339640049658947409/200000000000000000:ℚ) (21750054456935,21775338227552), powerIntervalFromScaled (1769372158898623051/1000000000000000000:ℚ) (23100562167828,23129499044949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067)⟩,⟨powerIntervalFromScaled (245526893927567409/200000000000000000:ℚ) (13511082217458,13517162686649), powerIntervalFromScaled (1291651705634223051/1000000000000000000:ℚ) (14557357071082,14565532646872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36602295202316,36825944839367), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792)⟩,⟨powerIntervalFromScaled (333558299152967409/200000000000000000:ℚ) (21180992839631,21204774518995), powerIntervalFromScaled (1740421874006723051/1000000000000000000:ℚ) (22548098440714,22575526197337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814)⟩,⟨powerIntervalFromScaled (428152291385906097/250000000000000000:ℚ) (22021371757763,22047379590103), powerIntervalFromScaled (1784362791951563109/1000000000000000000:ℚ) (23388299862813,23418030605548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (309974563365131097/250000000000000000:ℚ) (13709587525410,13716056435875), powerIntervalFromScaled (1304454108347163109/1000000000000000000:ℚ) (14769558005462,14778172516521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36927905450332,37155089531792), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371)⟩,⟨powerIntervalFromScaled (420992717788756097/250000000000000000:ℚ) (21483171478092,21507747970760), powerIntervalFromScaled (1757218633607263109/1000000000000000000:ℚ) (22868115617993,22896415098051)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268)⟩,⟨powerIntervalFromScaled (345398128789841913/200000000000000000:ℚ) (22293238137924,22319976524060), powerIntervalFromScaled (1799326935369211177/1000000000000000000:ℚ) (23676657924901,23707189569553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567)⟩,⟨powerIntervalFromScaled (250426695515061913/200000000000000000:ℚ) (13908546966601,13915409527797), powerIntervalFromScaled (1317228794999111177/1000000000000000000:ℚ) (14982271815890,14991330907711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37255046005353,37485794864371), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088)⟩,⟨powerIntervalFromScaled (340028017876421913/200000000000000000:ℚ) (21786518880062,21811899669162), powerIntervalFromScaled (1774006537951211177/1000000000000000000:ℚ) (23189395582495,23218576979876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859)⟩,⟨powerIntervalFromScaled (34826891334198879/20000000000000000:ℚ) (22565640563110,22593115928763), powerIntervalFromScaled (362852892112968499/200000000000000000:ℚ) (23965622879151,23996962393600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (25286800581710879/20000000000000000:ℚ) (14107947523705,14115208886535), powerIntervalFromScaled (265995128242068499/200000000000000000:ℚ) (15195485082865,15204994340356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37583717691373,37818061742088), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719)⟩,⟨powerIntervalFromScaled (34325980949168879/20000000000000000:ℚ) (22091023651886,22117218174407), powerIntervalFromScaled (358157094710168499/200000000000000000:ℚ) (23511926658217,23542000120018)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881)⟩,⟨powerIntervalFromScaled (1755670818189861289/1000000000000000000:ℚ) (22838566112291,22866784817002), powerIntervalFromScaled (1829175240233033171/1000000000000000000:ℚ) (24255181363847,24287335647705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1276517796231561289/1000000000000000000:ℚ) (14307776316692,14315441573667), powerIntervalFromScaled (1342694523851533171/1000000000000000000:ℚ) (15409184523143,15419149470775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37913921329427,38151891066719), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850)⟩,⟨powerIntervalFromScaled (1732447643497461289/1000000000000000000:ℚ) (22396674513735,22423692160604), powerIntervalFromScaled (1807555328129933171/1000000000000000000:ℚ) (23835697282341,23866672908924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160)⟩,⟨powerIntervalFromScaled (6913942515230371/3906250000000000:ℚ) (23112001975670,23140970312982), powerIntervalFromScaled (922029574163907423/500000000000000000:ℚ) (24545320128477,24578296013250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (1258463543330249/976562500000000:ℚ) (14508020599804,14516094785205), powerIntervalFromScaled (677692660510757423/500000000000000000:ℚ) (15623356986794,15633783088748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38245657737617,38487283736850), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909)⟩,⟨powerIntervalFromScaled (6830413190211621/3906250000000000:ℚ) (22703460297144,22731310413306), powerIntervalFromScaled (912157995301357423/500000000000000000:ℚ) (24160696002829,24192583847881)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061)⟩,⟨powerIntervalFromScaled (1784239850472300867/1000000000000000000:ℚ) (23385935452678,23415659650310), powerIntervalFromScaled (1858916060038903821/1000000000000000000:ℚ) (24836026031736,24869830280982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1300786535955200867/1000000000000000000:ℚ) (14708667758640,14717155848685), powerIntervalFromScaled (1368047912025003821/1000000000000000000:ℚ) (15837989454347,15848882114665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38578927731132,38824240647909), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186)⟩,⟨powerIntervalFromScaled (1764713347305300867/1000000000000000000:ℚ) (23011369942625,23040061827114), powerIntervalFromScaled (1841067351051403821/1000000000000000000:ℚ) (24486911476062,24519721546660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518)⟩,⟨powerIntervalFromScaled (56202575176565801/31250000000000000:ℚ) (23660353950026,23690840170053), powerIntervalFromScaled (936872925885678937/500000000000000000:ℚ) (25127286039636,25161925349131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41027415328678301/31250000000000000:ℚ) (14909705307340,14918612220346), powerIntervalFromScaled (690341088675828937/500000000000000000:ℚ) (16053069034051,16064433596784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38913732122272,39162762692186), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855)⟩,⟨powerIntervalFromScaled (13912736379921919/7812500000000000:ℚ) (23320392497345,23349935403371), powerIntervalFromScaled (928904650352528937/500000000000000000:ℚ) (24814332464570,24848074721238)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041)⟩,⟨powerIntervalFromScaled (362539367651921667/200000000000000000:ℚ) (23935244979840,23966499318871), powerIntervalFromScaled (1888548401123835229/1000000000000000000:ℚ) (25419087223635,25454568221531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (264987764929461667/200000000000000000:ℚ) (15111120885864,15120451482415), powerIntervalFromScaled (1393287998655035229/1000000000000000000:ℚ) (16268582959215,16280424708579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39250071720470,39502850758855), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002)⟩,⟨powerIntervalFromScaled (359387281398361667/200000000000000000:ℚ) (23630517112902,23660920247925), powerIntervalFromScaled (1874541731919935229/1000000000000000000:ℚ) (25142947834847,25177632191620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739)⟩,⟨powerIntervalFromScaled (9134415190975027/5000000000000000:ℚ) (24210596157809,24242624647166), powerIntervalFromScaled (1903323586867551373/1000000000000000000:ℚ) (25711416758822,25747746005809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6684855159867027/5000000000000000:ℚ) (15312902257365,15322661340478), powerIntervalFromScaled (1405865258731951373/1000000000000000000:ℚ) (16484518585637,16496842746163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39587947332312,39844505734002), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643)⟩,⟨powerIntervalFromScaled (9065158508598027/5000000000000000:ℚ) (23941733043142,23973005568951), powerIntervalFromScaled (1891264538157951373/1000000000000000000:ℚ) (25472746555193,25508382879681)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332)⟩,⟨powerIntervalFromScaled (920520448199830787/500000000000000000:ℚ) (24486395201413,24519203807309), powerIntervalFromScaled (47951782223168239/25000000000000000:ℚ) (26004261922170,26041445911643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (674486903573730787/500000000000000000:ℚ) (15515037305650,15525229620945), powerIntervalFromScaled (35460346037583239/25000000000000000:ℚ) (16700863389136,16713675125826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39927359761560,40187728500643), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752)⟩,⟨powerIntervalFromScaled (914558022565230787/500000000000000000:ℚ) (24254029642065,24286180674861), powerIntervalFromScaled (47699440349218239/25000000000000000:ℚ) (25803717693677,25840315807127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174)⟩,⟨powerIntervalFromScaled (1855170304848613659/1000000000000000000:ℚ) (24762629928203,24796224551922), powerIntervalFromScaled (241598923544863857/125000000000000000:ℚ) (26297610090830,26335655249047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1360947045825613659/1000000000000000000:ℚ) (15717514032736,15728144268602), powerIntervalFromScaled (178866703999288857/125000000000000000:ℚ) (16917604963142,16930909381623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40268309809170,40532519938752), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279)⟩,⟨powerIntervalFromScaled (1845189342512013659/1000000000000000000:ℚ) (24567396361783,24600434972259), powerIntervalFromScaled (240585106871176357/125000000000000000:ℚ) (26135850416112,26173420093474)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264)⟩,⟨powerIntervalFromScaled (934635578265399891/500000000000000000:ℚ) (25039288254114,25073674732189), powerIntervalFromScaled (1947483767335304643/1000000000000000000:ℚ) (26591448740460,26630361426711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (686445322325449891/500000000000000000:ℚ) (15920320556462,15931393344232), powerIntervalFromScaled (1443424516315404643/1000000000000000000:ℚ) (17134731016379,17148533163061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40610798273320,40878880925279), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176)⟩,⟨powerIntervalFromScaled (930625750053049891/500000000000000000:ℚ) (24881822750559,24915757963979), powerIntervalFromScaled (1941374157826504643/1000000000000000000:ℚ) (26469133984125,26507684954116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265)⟩,⟨powerIntervalFromScaled (1883343345431890817/1000000000000000000:ℚ) (25316358191827,25351542296221), powerIntervalFromScaled (1962148309122615737/1000000000000000000:ℚ) (26885765443620,26925551950387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1384804501237390817/1000000000000000000:ℚ) (16123445108214,16134965022329), powerIntervalFromScaled (1455886381644515737/1000000000000000000:ℚ) (17352229370625,17366534232857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40954825949423,41226812334176), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415)⟩,⟨powerIntervalFromScaled (1877302425091790817/1000000000000000000:ℚ) (25197298450880,25232139247160), powerIntervalFromScaled (1958057420237615737/1000000000000000000:ℚ) (26803557753265,26843099698436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519)⟩,⟨powerIntervalFromScaled (1897386766518221807/1000000000000000000:ℚ) (25593827849189,25629815287474), powerIntervalFromScaled (988392449032235753/500000000000000000:ℚ) (27180547868195,27221214421320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1396688514153321807/1000000000000000000:ℚ) (16326876030690,16338847588876), powerIntervalFromScaled (734159558104435753/500000000000000000:ℚ) (17570087958537,17584900464765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41300393630151,41576315036415), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016)⟩,⟨powerIntervalFromScaled (1893342025569521807/1000000000000000000:ℚ) (25513813197605,25549568511398), powerIntervalFromScaled (987365270457085753/500000000000000000:ℚ) (27139111171188,27179653727989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (955700657859987231/500000000000000000:ℚ) (25871685427657,25908481843195), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (704271291452637231/500000000000000000:ℚ) (16530601775761,16543029439194), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41647502105455,41927389900016), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (954685105272637231/500000000000000000:ℚ) (25831356816161,25868035536934), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T1Pack4Fast.wy smallRowParametersB3T1Pack4Fast.wz smallRowParametersB3T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4953694273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3926286273129/8000000000000:ℚ)):ℝ)*|v|^p+(((143891/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5063136273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4490424273129/8000000000000:ℚ)):ℝ)*|v|^p+(((197723/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
