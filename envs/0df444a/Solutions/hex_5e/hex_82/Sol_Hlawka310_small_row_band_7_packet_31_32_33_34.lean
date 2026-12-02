-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_31_32_33_34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:53.60781+00:00
-- url     : https://prove2.me/submissions/e3573b41-db11-4f92-85dc-85bd31a1fa79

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

def smallRowParametersB7T31Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9048512273129/8000000000000:ℚ),(2604712273129/8000000000000:ℚ),(-39113/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445)⟩,⟨powerIntervalFromScaled (78435435335037231/500000000000000000:ℚ) (668073855145,670694919563), powerIntervalFromScaled (968227979660758421/1000000000000000000:ℚ) (9539282412470,9539933518107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (85843723/377904000:ℚ) (395178202428,401078803647)⟩,⟨powerIntervalFromScaled (19758910121287231/500000000000000000:ℚ) (89156662422,89767687416), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452)⟩,⟨powerIntervalFromScaled (14731051316787231/500000000000000000:ℚ) (58057097830,58491282085), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445), powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771)⟩,⟨powerIntervalFromScaled (34007821700303703/62500000000000000:ℚ) (4110560158727,4115851661055), powerIntervalFromScaled (41481825442917299/40000000000000000:ℚ) (10544951749679,10545762634641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (395178202428,401078803647), powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986)⟩,⟨powerIntervalFromScaled (32727185630547453/62500000000000000:ℚ) (3886411246480,3891729968240), powerIntervalFromScaled (36757761795725299/40000000000000000:ℚ) (8838357971608,8839937419364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452), powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534)⟩,⟨powerIntervalFromScaled (32583116920872453/62500000000000000:ℚ) (3861444140403,3866764755463), powerIntervalFromScaled (36351139426945299/40000000000000000:ℚ) (8695894763058,8697653272320)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771), powerIntervalFromScaled (20502227/535364000:ℚ) (8152129768,8422471803)⟩,⟨powerIntervalFromScaled (438960231097720029/500000000000000000:ℚ) (8267946292344,8270222174476), powerIntervalFromScaled (507813639955714671/500000000000000000:ℚ) (10228772333644,10229107628019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986), powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735)⟩,⟨powerIntervalFromScaled (433608253472570029/500000000000000000:ℚ) (8121100397265,8123546513848), powerIntervalFromScaled (497384382264464671/500000000000000000:ℚ) (9923672768612,9923782796133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534), powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431)⟩,⟨powerIntervalFromScaled (424830321937770029/500000000000000000:ℚ) (7882060117446,7884775106250), powerIntervalFromScaled (496263555494564671/500000000000000000:ℚ) (9891022055797,9891178891422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8152129768,8422471803), powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805)⟩,⟨powerIntervalFromScaled (30871696101772509/31250000000000000:ℚ) (9823650358436,9823903285406), powerIntervalFromScaled (536808120314085033/500000000000000000:ℚ) (11091748743405,11093414356790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735), powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027)⟩,⟨powerIntervalFromScaled (29701688082328759/31250000000000000:ℚ) (9284555496426,9285552884957), powerIntervalFromScaled (531546698938235033/500000000000000000:ℚ) (10933523590184,10934937762968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431), powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092)⟩,⟨powerIntervalFromScaled (14200427544187817/15625000000000000:ℚ) (8696577993270,8698335651787), powerIntervalFromScaled (522890192648685033/500000000000000000:ℚ) (10674760717227,10675770866160)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805), powerIntervalFromScaled (265308487/2141456000:ℚ) (105397796803,107622013444)⟩,⟨powerIntervalFromScaled (265311298304873149/250000000000000000:ℚ) (10905807232877,10907177701446), powerIntervalFromScaled (1081205663855511463/1000000000000000000:ℚ) (11206308747986,11208158459742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027), powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932)⟩,⟨powerIntervalFromScaled (254171047542673149/250000000000000000:ℚ) (10244303408777,10244661736943), powerIntervalFromScaled (1044252879155911463/1000000000000000000:ℚ) (10652024108238,10652999188922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445)⟩,⟨powerIntervalFromScaled (241918544979848149/250000000000000000:ℚ) (9531312875145,9531974965133), powerIntervalFromScaled (1002964791229211463/1000000000000000000:ℚ) (10043277264810,10043340115742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (265308487/2141456000:ℚ) (105397796803,107622013444), powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340)⟩,⟨powerIntervalFromScaled (534094170658166077/500000000000000000:ℚ) (11010043672182,11011579033407), powerIntervalFromScaled (1087818839917392897/1000000000000000000:ℚ) (11306433889266,11308445895218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932), powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892)⟩,⟨powerIntervalFromScaled (508346440480566077/500000000000000000:ℚ) (10244431148838,10244789666594), powerIntervalFromScaled (1043768471402392897/1000000000000000000:ℚ) (10644816984826,10645780964159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341)⟩,⟨powerIntervalFromScaled (479873548458116077/500000000000000000:ℚ) (9417467662107,9418285608855), powerIntervalFromScaled (995106448934592897/1000000000000000000:ℚ) (9928594238070,9928697196691)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340), powerIntervalFromScaled (739007411/4282912000:ℚ) (217001642312,220848230680)⟩,⟨powerIntervalFromScaled (1075778663490658733/1000000000000000000:ℚ) (11124352129669,11126069962756), powerIntervalFromScaled (43437109994294407/40000000000000000:ℚ) (11277773726096,11279739144428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892), powerIntervalFromScaled (10509804563/34263296000:ℚ) (760586818107,769628495835)⟩,⟨powerIntervalFromScaled (1020900636975158733/1000000000000000000:ℚ) (10306336898422,10306787567382), powerIntervalFromScaled (41398076857530407/40000000000000000:ℚ) (10513910898528,10514674476598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341), powerIntervalFromScaled (5159579209/12848736000:ℚ) (1368306703005,1380848128570)⟩,⟨powerIntervalFromScaled (959778673701658733/1000000000000000000:ℚ) (9417920297038,9418737628040), powerIntervalFromScaled (39134284873846407/40000000000000000:ℚ) (9685417303685,9685865295214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (739007411/4282912000:ℚ) (217001642312,220848230680), powerIntervalFromScaled (80847089/428291200:ℚ) (263947172861,268384705075)⟩,⟨powerIntervalFromScaled (269039242087779079/250000000000000000:ℚ) (11130059017980,11131786005866), powerIntervalFromScaled (67892402477001901/62500000000000000:ℚ) (11283086830372,11285060877278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10509804563/34263296000:ℚ) (760586818107,769628495835), powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568)⟩,⟨powerIntervalFromScaled (254489829400454079/250000000000000000:ℚ) (10263050999367,10263437177181), powerIntervalFromScaled (64494995128283151/62500000000000000:ℚ) (10469010335653,10469705719799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5159579209/12848736000:ℚ) (1368306703005,1380848128570), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1491661316493,1504737453231)⟩,⟨powerIntervalFromScaled (238130423383879079/250000000000000000:ℚ) (9314076379433,9315034148627), powerIntervalFromScaled (60696745847670651/62500000000000000:ℚ) (9581337168217,9581930150960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (9/64:ℚ) (138923695454,141675809230)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (263947172861,268384705075), powerIntervalFromScaled (877934369/4282912000:ℚ) (315904579398,320950969982)⟩,⟨powerIntervalFromScaled (537757093692178237/500000000000000000:ℚ) (11120362942810,11122074379101), powerIntervalFromScaled (542814498250623937/500000000000000000:ℚ) (11273248102202,11275206173708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568), powerIntervalFromScaled (34495841059/102789888000:ℚ) (925293758635,935451916942)⟩,⟨powerIntervalFromScaled (507032046344178237/500000000000000000:ℚ) (10205815214044,10206116523927), powerIntervalFromScaled (513973982922623937/500000000000000000:ℚ) (10410281570461,10410888180779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1491661316493,1504737453231), powerIntervalFromScaled (5576360083/12848736000:ℚ) (1620798702965,1634384279877)⟩,⟨powerIntervalFromScaled (472085428197428237/500000000000000000:ℚ) (9195030359096,9196147066159), powerIntervalFromScaled (481428791069023937/500000000000000000:ℚ) (9462087604552,9462844701218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (138923695454,141675809230), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (877934369/4282912000:ℚ) (315904579398,320950969982), powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515)⟩,⟨powerIntervalFromScaled (107385155371744213/100000000000000000:ℚ) (11095295157898,11096966444716), powerIntervalFromScaled (1083980911178315971/1000000000000000000:ℚ) (11248292579802,11250210186300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34495841059/102789888000:ℚ) (925293758635,935451916942), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359)⟩,⟨powerIntervalFromScaled (100922003073304213/100000000000000000:ℚ) (10134777967453,10134974593091), powerIntervalFromScaled (1023041993254615971/1000000000000000000:ℚ) (10337886161512,10338384001642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5576360083/12848736000:ℚ) (1620798702965,1634384279877), powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116)⟩,⟨powerIntervalFromScaled (93473075915734213/100000000000000000:ℚ) (9061039521590,9062332453454), powerIntervalFromScaled (953491498821615971/1000000000000000000:ℚ) (9327932793346,9328871919494)⟩⟩]))

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515), powerIntervalFromScaled (543162403/2141456000:ℚ) (502574893459,509516888568)⟩,⟨powerIntervalFromScaled (1064365042065470289/1000000000000000000:ℚ) (10952606476808,10954050799513), powerIntervalFromScaled (67745149432872783/62500000000000000:ℚ) (11247406778307,11249322949967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359), powerIntervalFromScaled (19472741057/51394944000:ℚ) (1205437194155,1217193209159)⟩,⟨powerIntervalFromScaled (993597410006370289/1000000000000000000:ℚ) (9906607217819,9906741729932), powerIntervalFromScaled (63737140120904033/62500000000000000:ℚ) (10290047924733,10290474293924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116), powerIntervalFromScaled (3100765697/6424368000:ℚ) (2043299453031,2058238195663)⟩,⟨powerIntervalFromScaled (909492911355970289/1000000000000000000:ℚ) (8705883060664,8707629124988), powerIntervalFromScaled (59102588161435283/62500000000000000:ℚ) (9215958898600,9217047824604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (502574893459,509516888568), powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170)⟩,⟨powerIntervalFromScaled (1054905349438637619/1000000000000000000:ℚ) (10810900908888,10812122501536), powerIntervalFromScaled (537379111353341827/500000000000000000:ℚ) (11108962941009,11110656108464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19472741057/51394944000:ℚ) (1205437194155,1217193209159), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1414632981216,1427380990392)⟩,⟨powerIntervalFromScaled (978324131416437619/1000000000000000000:ℚ) (9684940208478,9685388868337), powerIntervalFromScaled (502235996318541827/500000000000000000:ℚ) (10065300509439,10065395448380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3100765697/6424368000:ℚ) (2043299453031,2058238195663), powerIntervalFromScaled (1654578067/3212184000:ℚ) (2354579343947,2370251670192)⟩,⟨powerIntervalFromScaled (884037063436437619/1000000000000000000:ℚ) (8352230834384,8354407300615), powerIntervalFromScaled (460342883374741827/500000000000000000:ℚ) (8862840169698,8864388510203)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (531177952178862769/500000000000000000:ℚ) (10922461213451,10923857930412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1414632981216,1427380990392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325)⟩,⟨powerIntervalFromScaled (186939536150377817/200000000000000000:ℚ) (9060571105242,9061864648170), powerIntervalFromScaled (493113350939312769/500000000000000000:ℚ) (9799435724382,9799723025490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/3212184000:ℚ) (2354579343947,2370251670192), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (163665717540677817/200000000000000000:ℚ) (7461089506645,7464252320602), powerIntervalFromScaled (446116032802762769/500000000000000000:ℚ) (8465576708789,8467617544506)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699)⟩,⟨powerIntervalFromScaled (7850270907301/10000000000000:ℚ) (7021734238287,7025327767011), powerIntervalFromScaled (270340472393201851/250000000000000000:ℚ) (11208670812838,11210524338388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648)⟩,⟨powerIntervalFromScaled (104959678443/156250000000:ℚ) (5592065700917,5596771050766), powerIntervalFromScaled (248644761293701851/250000000000000000:ℚ) (9920908104499,9921022101469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062)⟩,⟨powerIntervalFromScaled (2218178361469/5000000000000:ℚ) (3050463568276,3055708992079), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (221749690857664967/500000000000000000:ℚ) (3049094661097,3054339714839), powerIntervalFromScaled (518649447437579971/500000000000000000:ℚ) (10548708447192,10549525066442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144)⟩,⟨powerIntervalFromScaled (166933251568864967/500000000000000000:ℚ) (2013822392653,2018497814344), powerIntervalFromScaled (461986949193379971/500000000000000000:ℚ) (8909117385050,8910606658640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (347708185204279971/500000000000000000:ℚ) (5882293794167,5886812315155)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737)⟩,⟨powerIntervalFromScaled (2904640999914701/40000000000000000:ℚ) (216851606232,218057135710), powerIntervalFromScaled (62103877504440047/62500000000000000:ℚ) (9907548576477,9907681739093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55227587909240047/62500000000000000:ℚ) (8346770672950,8348953616963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22940779114013299/40000000000000000:ℚ) (4438947907551,4444167844231)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737), powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171)⟩,⟨powerIntervalFromScaled (77245232200041579/1000000000000000000:ℚ) (237339571771,238627822830), powerIntervalFromScaled (669357799180866567/1000000000000000000:ℚ) (5563095862716,5567818683818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797)⟩,⟨powerIntervalFromScaled (36014665537441579/1000000000000000000:ℚ) (77850698411,78399621611), powerIntervalFromScaled (596664950746966567/1000000000000000000:ℚ) (4703060222162,4708196957928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649102639657358421/1000000000000000000:ℚ) (5318900218304,5323761524976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (303212835881612769/500000000000000000:ℚ) (4815873596159,4820968181079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (282740521495162769/500000000000000000:ℚ) (4348354932983,4353598238135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (57143503185687231/500000000000000000:ℚ) (420623977740,422557022316), powerIntervalFromScaled (6906975357184621/7812500000000000:ℚ) (8353000734072,8355176286501)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T31Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T31Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (287403786161662769/500000000000000000:ℚ) (4453519389411,4458735316226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231), powerIntervalFromScaled (1753110803/2141456000:ℚ) (6464850092103,6477798830102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (149577436723155381/1000000000000000000:ℚ) (623189379588,625697315061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053), powerIntervalFromScaled (19124323/30232320:ℚ) (3684934864005,3701848743280)⟩,⟨powerIntervalFromScaled (9590964291209953/62500000000000000:ℚ) (646932355971,649500698035), powerIntervalFromScaled (424326259825955381/1000000000000000000:ℚ) (2858466107823,2863650755058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752)⟩,⟨powerIntervalFromScaled (6047035469509953/62500000000000000:ℚ) (329781175803,331413402022), powerIntervalFromScaled (390928042874055381/1000000000000000000:ℚ) (2535846796457,2540886566990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1753110803/2141456000:ℚ) (6464850092103,6477798830102), powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9294046212725299/40000000000000000:ℚ) (1185893483081,1189557903557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3684934864005,3701848743280), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (272947236602518643/1000000000000000000:ℚ) (1500400277222,1504524302008), powerIntervalFromScaled (20413707125117299/40000000000000000:ℚ) (3743139652141,3748466036728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752), powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666)⟩,⟨powerIntervalFromScaled (188432155065918643/1000000000000000000:ℚ) (873222802925,876309087848), powerIntervalFromScaled (18144788710937299/40000000000000000:ℚ) (3151268711500,3156538968918)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7651663499190,7661064038270)⟩,⟨powerIntervalFromScaled (55499422695820029/500000000000000000:ℚ) (403063110176,404940439561), powerIntervalFromScaled (6790110532864861/31250000000000000:ℚ) (1075249449613,1078724855766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074)⟩,⟨powerIntervalFromScaled (193539772805620029/500000000000000000:ℚ) (2499461249726,2504481083882), powerIntervalFromScaled (15477336882814861/31250000000000000:ℚ) (3582798217055,3588123750854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728)⟩,⟨powerIntervalFromScaled (143464043922920029/500000000000000000:ℚ) (1613982792205,1618248122640), powerIntervalFromScaled (6416392238027743/15625000000000000:ℚ) (2724876727726,2730008142805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7651663499190,7661064038270), powerIntervalFromScaled (7670051947/8565824000:ℚ) (7860018451213,7868705184103)⟩,⟨powerIntervalFromScaled (153271621287636277/1000000000000000000:ℚ) (645800687630,648366179582), powerIntervalFromScaled (204267978025625311/1000000000000000000:ℚ) (982472129562,985776372687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5101892377509,5117666431388)⟩,⟨powerIntervalFromScaled (428375496559136277/1000000000000000000:ℚ) (2898401511583,2903600297721), powerIntervalFromScaled (481016736002425311/1000000000000000000:ℚ) (3433129828216,3438445203941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965)⟩,⟨powerIntervalFromScaled (319968185601436277/1000000000000000000:ℚ) (1892541517109,1897105873488), powerIntervalFromScaled (380689617098225311/1000000000000000000:ℚ) (2439415580812,2444400832243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7670051947/8565824000:ℚ) (7860018451213,7868705184103), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273)⟩,⟨powerIntervalFromScaled (40017001657856503/250000000000000000:ℚ) (688057288342,690727294259), powerIntervalFromScaled (104385981056514671/500000000000000000:ℚ) (1014278092433,1017642386980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5101892377509,5117666431388), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752)⟩,⟨powerIntervalFromScaled (108496263295881503/250000000000000000:ℚ) (2954013361602,2959230512253), powerIntervalFromScaled (242292284741714671/500000000000000000:ℚ) (3470392565747,3475711337641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965), powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231)⟩,⟨powerIntervalFromScaled (79257064258906503/250000000000000000:ℚ) (1867192975419,1871732719334), powerIntervalFromScaled (187981874611814671/500000000000000000:ℚ) (2395304362435,2400262847773)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273), powerIntervalFromScaled (15621936209/17131648000:ℚ) (8178240246235,8185788269993)⟩,⟨powerIntervalFromScaled (5465152654310009/31250000000000000:ℚ) (783051256277,785942789901), powerIntervalFromScaled (99705157154879009/500000000000000000:ℚ) (948529118838,951767627515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752), powerIntervalFromScaled (1524146347/2015488000:ℚ) (5438126014782,5453342850094)⟩,⟨powerIntervalFromScaled (875252786968399/1953125000000000:ℚ) (3095707347755,3100964504527), powerIntervalFromScaled (237037626506029009/500000000000000000:ℚ) (3360997228866,3366304361438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166)⟩,⟨powerIntervalFromScaled (1276513093439923/3906250000000000:ℚ) (1951750662637,1956370604165), powerIntervalFromScaled (178431711685479009/500000000000000000:ℚ) (2219636092343,2224476092437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (15621936209/17131648000:ℚ) (8178240246235,8185788269993), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8285834665329,8292984763798)⟩,⟨powerIntervalFromScaled (11000400721857029/62500000000000000:ℚ) (790397875747,793305817834), powerIntervalFromScaled (49978766214067929/250000000000000000:ℚ) (952038515676,955283901266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1524146347/2015488000:ℚ) (5438126014782,5453342850094), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821)⟩,⟨powerIntervalFromScaled (28032846509213279/62500000000000000:ℚ) (3099705580903,3104963728296), powerIntervalFromScaled (118481622000392929/250000000000000000:ℚ) (3359456629233,3364763561481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166), powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795)⟩,⟨powerIntervalFromScaled (20170267296875779/62500000000000000:ℚ) (1916402673576,1920989748763), powerIntervalFromScaled (88076802115917929/250000000000000000:ℚ) (2178359767031,2183169062540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8285834665329,8292984763798), powerIntervalFromScaled (15809824419/17131648000:ℚ) (8394190700696,8400933604133)⟩,⟨powerIntervalFromScaled (88232668718120643/500000000000000000:ℚ) (793410327361,796324968991), powerIntervalFromScaled (99879687661357543/500000000000000000:ℚ) (950955611587,954198877153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5668747521464,5683526739427)⟩,⟨powerIntervalFromScaled (224103011953420643/500000000000000000:ℚ) (3096480357035,3101737705914), powerIntervalFromScaled (236531985931857543/500000000000000000:ℚ) (3350528867332,3355834618562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052)⟩,⟨powerIntervalFromScaled (158935742872170643/500000000000000000:ℚ) (1874452398290,1878999241466), powerIntervalFromScaled (173481186791807543/500000000000000000:ℚ) (2130251807484,2135023885574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (15809824419/17131648000:ℚ) (8394190700696,8400933604133), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646)⟩,⟨powerIntervalFromScaled (17626600941751571/100000000000000000:ℚ) (792101467208,795013200039), powerIntervalFromScaled (198948037769679289/1000000000000000000:ℚ) (945318621646,948550822639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5668747521464,5683526739427), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977)⟩,⟨powerIntervalFromScaled (44717508238441571/100000000000000000:ℚ) (3086081302092,3091336043194), powerIntervalFromScaled (471492355692879289/1000000000000000000:ℚ) (3334280612002,3339584125402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530)⟩,⟨powerIntervalFromScaled (31223303192911571/100000000000000000:ℚ) (1826079955183,1830578717033), powerIntervalFromScaled (340833393093479289/1000000000000000000:ℚ) (2075504926483,2080232734915)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (39/128:ℚ) (749554316471,758515680318)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646), powerIntervalFromScaled (31901481153/34263296000:ℚ) (8558154571418,8564269181646)⟩,⟨powerIntervalFromScaled (180895163899878597/1000000000000000000:ℚ) (822673290155,825652157313), powerIntervalFromScaled (192832592303781801/1000000000000000000:ℚ) (903172080668,906319989457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977), powerIntervalFromScaled (160695948481/205579776000:ℚ) (5845120847575,5859536302019)⟩,⟨powerIntervalFromScaled (451368451862578597/1000000000000000000:ℚ) (3128448351963,3133713401662), powerIntervalFromScaled (464563039963481801/1000000000000000000:ℚ) (3262939429946,3268231754004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530), powerIntervalFromScaled (2951065361/3426329600:ℚ) (7221481864939,7232273279081)⟩,⟨powerIntervalFromScaled (314094754156378597/1000000000000000000:ℚ) (1842007578409,1846522374612), powerIntervalFromScaled (329271492527681801/1000000000000000000:ℚ) (1973462360420,1978102028583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (749554316471,758515680318), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (31901481153/34263296000:ℚ) (8558154571418,8564269181646), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8613190886213,8619091371235)⟩,⟨powerIntervalFromScaled (90121904061359729/500000000000000000:ℚ) (818349570397,821319044336), powerIntervalFromScaled (192001498833081651/1000000000000000000:ℚ) (897491305134,900627637265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160695948481/205579776000:ℚ) (5845120847575,5859536302019), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5904562411941,5918849744398)⟩,⟨powerIntervalFromScaled (225133985403209729/500000000000000000:ℚ) (3117312184918,3122574605921), powerIntervalFromScaled (463304871217381651/1000000000000000000:ℚ) (3250038187127,3255328248107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2951065361/3426329600:ℚ) (7221481864939,7232273279081), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7304557671707,7315089402132)⟩,⟨powerIntervalFromScaled (155322002516509729/500000000000000000:ℚ) (1812519892886,1817004845286), powerIntervalFromScaled (325668769480981651/1000000000000000000:ℚ) (1941998885971,1946609853695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (37/128:ℚ) (668285479119,676631336348)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8613190886213,8619091371235), powerIntervalFromScaled (32089369363/34263296000:ℚ) (8668418215282,8674102216698)⟩,⟨powerIntervalFromScaled (179430806778298763/1000000000000000000:ℚ) (812962938080,815920663271), powerIntervalFromScaled (191009026183929489/1000000000000000000:ℚ) (890722287328,893844757004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5904562411941,5918849744398), powerIntervalFromScaled (54063699121/68526592000:ℚ) (5964329658296,5978485405252)⟩,⟨powerIntervalFromScaled (448992487922898763/1000000000000000000:ℚ) (3104420796200,3109680102264), powerIntervalFromScaled (461871873611129489/1000000000000000000:ℚ) (3235363907212,3240651303980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7304557671707,7315089402132), powerIntervalFromScaled (44731722541/51394944000:ℚ) (7388148073667,7398414151164)⟩,⟨powerIntervalFromScaled (306999613331698763/1000000000000000000:ℚ) (1781540968796,1785993819395), powerIntervalFromScaled (321872347634529489/1000000000000000000:ℚ) (1909016937989,1913597027267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (668285479119,676631336348), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (32089369363/34263296000:ℚ) (8668418215282,8674102216698), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8723836659455,8729301812086)⟩,⟨powerIntervalFromScaled (44614194905693097/250000000000000000:ℚ) (806524207577,809467821355), powerIntervalFromScaled (189855845700064339/1000000000000000000:ℚ) (882877520817,885983831630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54063699121/68526592000:ℚ) (5964329658296,5978485405252), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746)⟩,⟨powerIntervalFromScaled (111885651764193097/250000000000000000:ℚ) (3089787238980,3095042915230), powerIntervalFromScaled (460264701398664339/1000000000000000000:ℚ) (3218930977398,3224215276302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44731722541/51394944000:ℚ) (7388148073667,7398414151164), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696)⟩,⟨powerIntervalFromScaled (75790540765443097/250000000000000000:ℚ) (1749103660823,1753522061808), powerIntervalFromScaled (317882859861564339/1000000000000000000:ℚ) (1874550379693,1879097318410)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (35/128:ℚ) (592039390499,599766248039)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8723836659455,8729301812086), powerIntervalFromScaled (32277257573/34263296000:ℚ) (8779446319324,8784690251225)⟩,⟨powerIntervalFromScaled (177322360333124383/1000000000000000000:ℚ) (799045609795,801972739521), powerIntervalFromScaled (188542644027318269/1000000000000000000:ℚ) (873970881365,877058723468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746), powerIntervalFromScaled (32737249249/41115955200:ℚ) (6084842279724,6098724394077)⟩,⟨powerIntervalFromScaled (445918946047924383/1000000000000000000:ℚ) (3073425643628,3078677142623), powerIntervalFromScaled (458484024214518269/1000000000000000000:ℚ) (3200754859484,3206035590457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696), powerIntervalFromScaled (45197464667/51394944000:ℚ) (7556874595907,7566591331298)⟩,⟨powerIntervalFromScaled (299132252325824383/1000000000000000000:ℚ) (1715242638426,1719624147826), powerIntervalFromScaled (313700954520818269/1000000000000000000:ℚ) (1838634860178,1843146277769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (592039390499,599766248039), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (32277257573/34263296000:ℚ) (8779446319324,8784690251225), powerIntervalFromScaled (952094167/1007744000:ℚ) (8835247295237,8840267627712)⟩,⟨powerIntervalFromScaled (176028197203690009/1000000000000000000:ℚ) (790540797979,793449058294), powerIntervalFromScaled (37414024778770897/200000000000000000:ℚ) (864017633885,867084681251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32737249249/41115955200:ℚ) (6084842279724,6098724394077), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6145588193625,6159328225482)⟩,⟨powerIntervalFromScaled (444122137426690009/1000000000000000000:ℚ) (3055351220785,3060597958635), powerIntervalFromScaled (91306105570770897/200000000000000000:ℚ) (3180852093445,3186128746167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45197464667/51394944000:ℚ) (7556874595907,7566591331298), powerIntervalFromScaled (267237269/302323200:ℚ) (7642011677425,7651444659613)⟩,⟨powerIntervalFromScaled (294910494013590009/1000000000000000000:ℚ) (1679994432997,1684336510448), powerIntervalFromScaled (61865459247110897/200000000000000000:ℚ) (1801307859363,1805781282588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (33/128:ℚ) (520766039599,527873202273)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8835247295237,8840267627712), powerIntervalFromScaled (32465145783/34263296000:ℚ) (8891239687306,8896034034920)⟩,⟨powerIntervalFromScaled (174574953896358971/1000000000000000000:ℚ) (781024856700,783911846870), powerIntervalFromScaled (185439004956760369/1000000000000000000:ℚ) (853034442347,856078350129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6145588193625,6159328225482), powerIntervalFromScaled (165181395127/205579776000:ℚ) (6206660867189,6220255282251)⟩,⟨powerIntervalFromScaled (442152829163258971/1000000000000000000:ℚ) (3035580265545,3040821618082), powerIntervalFromScaled (454404915117960369/1000000000000000000:ℚ) (3159240302147,3164512322263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7642011677425,7651444659613), powerIntervalFromScaled (15221068931/17131648000:ℚ) (7727665276653,7736808408373)⟩,⟨powerIntervalFromScaled (290497516551058971/1000000000000000000:ℚ) (1643397490123,1647697492754), powerIntervalFromScaled (304762566737960369/1000000000000000000:ℚ) (1762608737722,1767041586554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (520766039599,527873202273), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (32465145783/34263296000:ℚ) (8891239687306,8896034034920), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995)⟩,⟨powerIntervalFromScaled (172963310253376063/1000000000000000000:ℚ) (770514314159,773377615519), powerIntervalFromScaled (91825012358635033/500000000000000000:ℚ) (841039382743,844057784745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165181395127/205579776000:ℚ) (6206660867189,6220255282251), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (440011685480176063/1000000000000000000:ℚ) (3014130162812,3019365461816), powerIntervalFromScaled (226053953364485033/500000000000000000:ℚ) (3135938197225,3141204982620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15221068931/17131648000:ℚ) (7727665276653,7736808408373), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417)⟩,⟨powerIntervalFromScaled (285893964711176063/1000000000000000000:ℚ) (1605492227464,1609747405927), powerIntervalFromScaled (150003732891285033/500000000000000000:ℚ) (1722578791223,1726968374883)⟩⟩]))

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9060366357989,9064468371220)⟩,⟨powerIntervalFromScaled (41390139360473149/250000000000000000:ℚ) (722818359287,725571506484), powerIntervalFromScaled (185239078000428573/1000000000000000000:ℚ) (851691280209,854732344174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6391842109981,6404978293518)⟩,⟨powerIntervalFromScaled (107877391303023149/250000000000000000:ℚ) (2929430848823,2934640070272), powerIntervalFromScaled (453175380808528573/1000000000000000000:ℚ) (3146760467249,3152029714877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417), powerIntervalFromScaled (7726969997/8565824000:ℚ) (7987729926426,7995966606362)⟩,⟨powerIntervalFromScaled (68102683481923149/250000000000000000:ℚ) (1496093989463,1500212417505), powerIntervalFromScaled (298597850624328573/1000000000000000000:ℚ) (1710768073464,1715144635799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9060366357989,9064468371220), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119)⟩,⟨powerIntervalFromScaled (161513742119759573/1000000000000000000:ℚ) (697154532453,699846538093), powerIntervalFromScaled (180606828981611463/1000000000000000000:ℚ) (820758427486,823733138708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6391842109981,6404978293518), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056)⟩,⟨powerIntervalFromScaled (426309456426059573/1000000000000000000:ℚ) (2878003450085,2883195114620), powerIntervalFromScaled (447459253782411463/1000000000000000000:ℚ) (3088946622804,3094202087499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (7987729926426,7995966606362), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8163697614438,8171298927981)⟩,⟨powerIntervalFromScaled (262154327733559573/1000000000000000000:ℚ) (1414526093445,1418535058288), powerIntervalFromScaled (287870472137911463/1000000000000000000:ℚ) (1621732436108,1626006976117)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297)⟩,⟨powerIntervalFromScaled (72684763210316077/500000000000000000:ℚ) (597745624617,600187367961), powerIntervalFromScaled (180950981871392897/1000000000000000000:ℚ) (823044145800,826023817099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444)⟩,⟨powerIntervalFromScaled (203848193552966077/500000000000000000:ℚ) (2696302391496,2701421204917), powerIntervalFromScaled (446665125876292897/1000000000000000000:ℚ) (3080941477721,3086194911187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8163697614438,8171298927981), powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032)⟩,⟨powerIntervalFromScaled (116601247623566077/500000000000000000:ℚ) (1192246348172,1195921153098), powerIntervalFromScaled (281988858153892897/1000000000000000000:ℚ) (1573557497904,1577773907394)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692)⟩,⟨powerIntervalFromScaled (110556080089458733/1000000000000000000:ℚ) (400716569616,402586371069), powerIntervalFromScaled (175191234683115971/1000000000000000000:ℚ) (785055867546,787951888289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565)⟩,⟨powerIntervalFromScaled (367292805902158733/1000000000000000000:ℚ) (2315033697164,2319940441998), powerIntervalFromScaled (438465086025215971/1000000000000000000:ℚ) (2998666118706,3003896916553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065)⟩,⟨powerIntervalFromScaled (171212539052158733/1000000000000000000:ℚ) (759147475383,761984923867), powerIntervalFromScaled (263384490146515971/1000000000000000000:ℚ) (1424233089079,1428255430412)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (70220355126012769/500000000000000000:ℚ) (568371975778,570735344212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (199087728158812769/500000000000000000:ℚ) (2604815783488,2609891277931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (100682149120912769/500000000000000000:ℚ) (962137337858,965402408401)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (834523433413/5000000000000:ℚ) (731406978147,734180289349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1573797636551/5000000000000:ℚ) (1847705485840,1852225969593)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830)⟩,⟨powerIntervalFromScaled (75004367589578597/1000000000000000000:ℚ) (227349110990,228597360340), powerIntervalFromScaled (83805753665435033/500000000000000000:ℚ) (735936189328,738720075003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802)⟩,⟨powerIntervalFromScaled (13078654035964967/500000000000000000:ℚ) (48794767562,49172048181), powerIntervalFromScaled (129545267548421403/1000000000000000000:ℚ) (505125421856,507312397258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953)⟩,⟨powerIntervalFromScaled (221969650023378597/1000000000000000000:ℚ) (1109293343930,1112828590622), powerIntervalFromScaled (178970237571585033/500000000000000000:ℚ) (2229429133860,2234276254867)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115)⟩,⟨powerIntervalFromScaled (54768874380470643/500000000000000000:ℚ) (395336113867,397188578792), powerIntervalFromScaled (161491531750779289/1000000000000000000:ℚ) (697014489546,699706157833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11900748061549,11910295311066)⟩,⟨powerIntervalFromScaled (25983361054120711/1000000000000000000:ℚ) (48321474696,48695782642), powerIntervalFromScaled (41571710631129357/500000000000000000:ℚ) (264272958123,265666074294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15875225271850,15909072947195)⟩,⟨powerIntervalFromScaled (149337204296320643/500000000000000000:ℚ) (1711408869833,1715786141670), powerIntervalFromScaled (373894402558779289/1000000000000000000:ℚ) (2376069201139,2381015647819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033)⟩,⟨powerIntervalFromScaled (1789997167131567/15625000000000000:ℚ) (422091549636,424029201548), powerIntervalFromScaled (42367036770767929/250000000000000000:ℚ) (747875200348,750686767256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11900748061549,11910295311066), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420)⟩,⟨powerIntervalFromScaled (2869593669557071/250000000000000000:ℚ) (14649272703,14788266768), powerIntervalFromScaled (2245046309621241/31250000000000000:ℚ) (213481026864,214672684751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15875225271850,15909072947195), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115)⟩,⟨powerIntervalFromScaled (1271899371571173/3906250000000000:ℚ) (1941454202624,1946064667030), powerIntervalFromScaled (101126300647817929/250000000000000000:ℚ) (2665527388969,2670632139730)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045)⟩,⟨powerIntervalFromScaled (130557190923955743/1000000000000000000:ℚ) (510899793084,513103329315), powerIntervalFromScaled (80462248369414671/500000000000000000:ℚ) (693442174687,696125223716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12426916016551,12439365180176)⟩,⟨powerIntervalFromScaled (8334837374035329/500000000000000000:ℚ) (25266128756,25485747000), powerIntervalFromScaled (49332820414144257/1000000000000000000:ℚ) (123280516547,124067211459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16641847860147,16680954944992)⟩,⟨powerIntervalFromScaled (364064974980355743/1000000000000000000:ℚ) (2285373536460,2290260150650), powerIntervalFromScaled (203744650866764671/500000000000000000:ℚ) (2694301931599,2699419846425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204)⟩,⟨powerIntervalFromScaled (32965324603831503/250000000000000000:ℚ) (518371923990,520596749783), powerIntervalFromScaled (163055004843029533/1000000000000000000:ℚ) (706894286972,709609655295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12426916016551,12439365180176), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358)⟩,⟨powerIntervalFromScaled (11127909641570467/1000000000000000000:ℚ) (14000493868,14134258694), powerIntervalFromScaled (11171514021543497/250000000000000000:ℚ) (106691908879,107395202782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16641847860147,16680954944992), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314)⟩,⟨powerIntervalFromScaled (94201782068356503/250000000000000000:ℚ) (2403157828997,2408121165159), powerIntervalFromScaled (421288288654029533/1000000000000000000:ℚ) (2828619267672,2833792821031)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139)⟩,⟨powerIntervalFromScaled (66322067705035021/500000000000000000:ℚ) (522873743099,525111319856), powerIntervalFromScaled (164667246458525311/1000000000000000000:ℚ) (717128078435,719867784812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12784522011729,12799002646401)⟩,⟨powerIntervalFromScaled (6045407415274689/1000000000000000000:ℚ) (5741707261,5804046509), powerIntervalFromScaled (20251216396514979/500000000000000000:ℚ) (92420291903,93048842939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314), powerIntervalFromScaled (10987164879/8565824000:ℚ) (17163774266138,17206556271273)⟩,⟨powerIntervalFromScaled (194583262261535021/500000000000000000:ℚ) (2519171967733,2524202696278), powerIntervalFromScaled (434709955071925311/1000000000000000000:ℚ) (2961224162554,2966443582803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942)⟩,⟨powerIntervalFromScaled (132901903062536277/1000000000000000000:ℚ) (524358758903,526600529463), powerIntervalFromScaled (82878525392791929/500000000000000000:ℚ) (724071899842,726827999234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12784522011729,12799002646401), powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992)⟩,⟨powerIntervalFromScaled (713121304708071/500000000000000000:ℚ) (696244530,705955847), powerIntervalFromScaled (36785659129163723/1000000000000000000:ℚ) (80297294358,80859847762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (17163774266138,17206556271273), powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570)⟩,⟨powerIntervalFromScaled (401139566311736277/1000000000000000000:ℚ) (2633191031773,2638280452084), powerIntervalFromScaled (223875172724191929/500000000000000000:ℚ) (3091882590655,3097138792794)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (57/128:ℚ) (1714310367254,1728235025897)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14700216484703,14726339470820)⟩,⟨powerIntervalFromScaled (140126690011521207/1000000000000000000:ℚ) (566516424699,568874769343), powerIntervalFromScaled (1241719639781059/7812500000000000:ℚ) (680986288772,683639074605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992), powerIntervalFromScaled (232463094817/205579776000:ℚ) (13056319532423,13072375262903)⟩,⟨powerIntervalFromScaled (201759590616389/31250000000000000:ℚ) (6320628714,6388365378), powerIntervalFromScaled (26043556790578793/1000000000000000000:ℚ) (48485096728,48860433117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570), powerIntervalFromScaled (22207200821/17131648000:ℚ) (17560927507233,17606555371296)⟩,⟨powerIntervalFromScaled (420218542393121207/1000000000000000000:ℚ) (2818132995418,2823302543119), powerIntervalFromScaled (1745944156013967/3906250000000000:ℚ) (3083930343324,3089184538704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1714310367254,1728235025897), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14700216484703,14726339470820), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186)⟩,⟨powerIntervalFromScaled (139944542081192873/1000000000000000000:ℚ) (565440986929,567796415856), powerIntervalFromScaled (79501572906866837/500000000000000000:ℚ) (681380841094,684034590581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232463094817/205579776000:ℚ) (13056319532423,13072375262903), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172)⟩,⟨powerIntervalFromScaled (2295795793833163/500000000000000000:ℚ) (3841731086,3885700564), powerIntervalFromScaled (24445153146807127/1000000000000000000:ℚ) (44200221952,44548352174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22207200821/17131648000:ℚ) (17560927507233,17606555371296), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17694400979974,17740994674632)⟩,⟨powerIntervalFromScaled (426015644334192873/1000000000000000000:ℚ) (2875106329601,2880296965721), powerIntervalFromScaled (226544200829166837/500000000000000000:ℚ) (3145878214829,3151147263750)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (59/128:ℚ) (1848160361878,1862529804509)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14847079159059,14874144507470)⟩,⟨powerIntervalFromScaled (139629319142024579/1000000000000000000:ℚ) (563581371624,565931751775), powerIntervalFromScaled (79466545349968937/500000000000000000:ℚ) (680942331118,683595009569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13239231669963,13256362193845)⟩,⟨powerIntervalFromScaled (1422570331281063/500000000000000000:ℚ) (1909324127,1933131613), powerIntervalFromScaled (22965213804275421/1000000000000000000:ℚ) (40346274512,40669418882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17694400979974,17740994674632), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17828419521742,17875987693245)⟩,⟨powerIntervalFromScaled (431714474472724579/1000000000000000000:ℚ) (2931463212621,2936673100907), powerIntervalFromScaled (229558704638718937/500000000000000000:ℚ) (3207216365260,3212498381682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1848160361878,1862529804509), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14847079159059,14874144507470), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950)⟩,⟨powerIntervalFromScaled (139180584311051899/1000000000000000000:ℚ) (560937457046,563280643745), powerIntervalFromScaled (79364738423189909/500000000000000000:ℚ) (679668315924,682317880341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13239231669963,13256362193845), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440)⟩,⟨powerIntervalFromScaled (608707002310091/500000000000000000:ℚ) (552487299,560380976), powerIntervalFromScaled (21604164598548101/1000000000000000000:ℚ) (36901432649,37201790546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17828419521742,17875987693245), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814)⟩,⟨powerIntervalFromScaled (437314620579351899/1000000000000000000:ℚ) (2987179202927,2992406582564), powerIntervalFromScaled (232524140766389909/500000000000000000:ℚ) (3267919395903,3273212573759)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (61/128:ℚ) (1987473316004,2002258324019)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14994729301212,15022748856749)⟩,⟨powerIntervalFromScaled (138597906902501389/1000000000000000000:ℚ) (557510220789,559844055884), powerIntervalFromScaled (158391839271637229/1000000000000000000:ℚ) (677557371742,680201768817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13423516585610,13441741815950)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20362425204198611/1000000000000000000:ℚ) (33844512180,34124258141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814), powerIntervalFromScaled (13510617343/10278988800:ℚ) (18098093100624,18147636262030)⟩,⟨powerIntervalFromScaled (442815676542101389/1000000000000000000:ℚ) (3042230429202,3047473613887), powerIntervalFromScaled (470880579799737229/1000000000000000000:ℚ) (3327962468459,3333265080766)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (1987473316004,2002258324019), powerIntervalFromScaled (123/256:ℚ) (2023159015170,2038043114003)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14994729301212,15022748856749), powerIntervalFromScaled (82685727411/68526592000:ℚ) (15031764950211,15060024913640)⟩,⟨powerIntervalFromScaled (141954846198195693/1000000000000000000:ℚ) (577345839837,579733380925), powerIntervalFromScaled (38546778247886231/250000000000000000:ℚ) (651443392663,654023067301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13423516585610,13441741815950), powerIntervalFromScaled (471654359603/411159552000:ℚ) (13469802485586,13488304516904)⟩,⟨powerIntervalFromScaled (746231670513769/250000000000000000:ℚ) (2047899453,2073224633), powerIntervalFromScaled (15166425362004307/1000000000000000000:ℚ) (22007999837,22203733151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (18098093100624,18147636262030), powerIntervalFromScaled (45113014831/34263296000:ℚ) (18165852665956,18215895016766)⟩,⟨powerIntervalFromScaled (452291226139395693/1000000000000000000:ℚ) (3137795890219,3143063102106), powerIntervalFromScaled (117443530826036231/250000000000000000:ℚ) (3316545094845,3321846034753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/256:ℚ) (2023159015170,2038043114003), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (82685727411/68526592000:ℚ) (15031764950211,15060024913640), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838)⟩,⟨powerIntervalFromScaled (70792213569139563/500000000000000000:ℚ) (575146373339,577528008629), powerIntervalFromScaled (15389547890209427/100000000000000000:ℚ) (649644202591,652219362775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (471654359603/411159552000:ℚ) (13469802485586,13488304516904), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849)⟩,⟨powerIntervalFromScaled (234418039680573/100000000000000000:ℚ) (1438816233,1457353463), powerIntervalFromScaled (7305909662110437/500000000000000000:ℚ) (20842312508,21029334499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45113014831/34263296000:ℚ) (18165852665956,18215895016766), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606)⟩,⟨powerIntervalFromScaled (227496599356389563/500000000000000000:ℚ) (3165216918895,3170490241475), powerIntervalFromScaled (47258963127889427/100000000000000000:ℚ) (3345622241559,3350927329056)⟩⟩]))

private theorem secondRLRRRRLChecked : secondRLRRRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (125/256:ℚ) (2095562914065,2110639217772)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838), powerIntervalFromScaled (82873615621/68526592000:ℚ) (15105984051034,15134727062564)⟩,⟨powerIntervalFromScaled (35295078103967333/250000000000000000:ℚ) (572749852327,575125038811), powerIntervalFromScaled (153570054173987371/1000000000000000000:ℚ) (647638400633,650208519418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849), powerIntervalFromScaled (94629901697/82231910400:ℚ) (13562632053081,13581691447636)⟩,⟨powerIntervalFromScaled (1733507318812629/1000000000000000000:ℚ) (925851212,938378021), powerIntervalFromScaled (3521810978107667/250000000000000000:ℚ) (19758340885,19937177006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606), powerIntervalFromScaled (135804786619/102789888000:ℚ) (18301781481350,18352828762486)⟩,⟨powerIntervalFromScaled (114417551001792333/250000000000000000:ℚ) (3192458673340,3197737726187), powerIntervalFromScaled (475380224166187371/1000000000000000000:ℚ) (3374520960351,3379829807598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/256:ℚ) (2095562914065,2110639217772), powerIntervalFromScaled (63/128:ℚ) (2132282113985,2147451470662)⟩ ![
    ⟨⟨powerIntervalFromScaled (82873615621/68526592000:ℚ) (15105984051034,15134727062564), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15143167521869,15172153175032)⟩,⟨powerIntervalFromScaled (70371225104158461/500000000000000000:ℚ) (570156764662,572524957009), powerIntervalFromScaled (30642156649400803/200000000000000000:ℚ) (645426256650,647990804963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94629901697/82231910400:ℚ) (13562632053081,13581691447636), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13609175766837,13628515727087)⟩,⟨powerIntervalFromScaled (230592309499197/200000000000000000:ℚ) (510284570,517634792), powerIntervalFromScaled (6796374793491539/500000000000000000:ℚ) (18753411050,18924580817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135804786619/102789888000:ℚ) (18301781481350,18352828762486), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18369950811181,18421503839282)⟩,⟨powerIntervalFromScaled (230161096619958461/500000000000000000:ℚ) (3219518361570,3224802773294), powerIntervalFromScaled (95629169934400803/200000000000000000:ℚ) (3403238358454,3408550587048)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2132282113985,2147451470662), powerIntervalFromScaled (127/256:ℚ) (2169346808881,2184607145100)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15143167521869,15172153175032), powerIntervalFromScaled (83061503831/68526592000:ℚ) (15180400285648,15209629326446)⟩,⟨powerIntervalFromScaled (1402707890411181/10000000000000000:ℚ) (567367670731,569728321163), powerIntervalFromScaled (30563522186525107/200000000000000000:ℚ) (643008109289,645566555802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13609175766837,13628515727087), powerIntervalFromScaled (158214885789/137053184000:ℚ) (13655805464708,13675427248991)⟩,⟨powerIntervalFromScaled (120519362574893/200000000000000000:ℚ) (197773557,200897680), powerIntervalFromScaled (131283864620819/10000000000000000:ℚ) (17824922247,17988939082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18369950811181,18421503839282), powerIntervalFromScaled (27254105749/20557977600:ℚ) (18438256808852,18490317775811)⟩,⟨powerIntervalFromScaled (4629491179723181/10000000000000000:ℚ) (3246393223989,3251682632171), powerIntervalFromScaled (96177291173825107/200000000000000000:ℚ) (3431771575263,3437086816178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/256:ℚ) (2169346808881,2184607145100), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (83061503831/68526592000:ℚ) (15180400285648,15209629326446), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (69882638891720029/500000000000000000:ℚ) (564383204324,566735762506), powerIntervalFromScaled (152390482409098511/1000000000000000000:ℚ) (640384366703,642936177705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158214885789/137053184000:ℚ) (13655805464708,13675427248991), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (82466480201489/1000000000000000000:ℚ) (10823746,11041048), powerIntervalFromScaled (6347102155279971/500000000000000000:ℚ) (16970356289,17127727415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27254105749/20557977600:ℚ) (18438256808852,18490317775811), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (232775465051920029/500000000000000000:ℚ) (3273080533016,3278374584141), powerIntervalFromScaled (483601991192298511/1000000000000000000:ℚ) (3460117781993,3465435675515)⟩⟩]))

private theorem secondRLRRRRRChecked : secondRLRRRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split secondRLRRRRL secondRLRRRRR

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRRLChecked secondRLRRRRRChecked

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (129/256:ℚ) (2244514648320,2259950602939)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (83249392041/68526592000:ℚ) (15255013729962,15284731786874)⟩,⟨powerIntervalFromScaled (139225865642571909/1000000000000000000:ℚ) (561204073566,563547986482), powerIntervalFromScaled (6077173728633299/40000000000000000:ℚ) (637555507311,640100146583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (28008223897/24185856000:ℚ) (13749322904940,13769512119151)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12290252569028091/1000000000000000000:ℚ) (16187287617,16338514003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (45578756957/34263296000:ℚ) (18575278966636,18628362399035)⟩,⟨powerIntervalFromScaled (468127581867971909/1000000000000000000:ℚ) (3299577592750,3304875942142), powerIntervalFromScaled (19451696177277299/40000000000000000:ℚ) (3488274181332,3493594376993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (129/256:ℚ) (2244514648320,2259950602939), powerIntervalFromScaled (65/128:ℚ) (2282618767349,2298139301022)⟩ ![
    ⟨⟨powerIntervalFromScaled (83249392041/68526592000:ℚ) (15255013729962,15284731786874), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15292394429438,15322358116248)⟩,⟨powerIntervalFromScaled (69326251079625041/500000000000000000:ℚ) (557831061904,560165773744), powerIntervalFromScaled (59153960643907/390625000000000:ℚ) (634522080602,637059009291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28008223897/24185856000:ℚ) (13749322904940,13769512119151), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13796210693298,13816685516825)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5958290171474959/500000000000000000:ℚ) (15473393971,15618970341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45578756957/34263296000:ℚ) (18575278966636,18628362399035), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18643995206065,18697593171063)⟩,⟨powerIntervalFromScaled (235339512913325041/500000000000000000:ℚ) (3325881738626,3331184050380), powerIntervalFromScaled (3055985279561887/6250000000000000:ℚ) (3516238007119,3521560163633)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2282618767349,2298139301022), powerIntervalFromScaled (131/256:ℚ) (2321070330416,2336673250099)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15292394429438,15322358116248), powerIntervalFromScaled (83437280251/68526592000:ℚ) (15329824459740,15360034525287)⟩,⟨powerIntervalFromScaled (138045137203385869/1000000000000000000:ℚ) (554265029151,556589981196), powerIntervalFromScaled (150904816753520619/1000000000000000000:ℚ) (631284707997,633813384488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13796210693298,13816685516825), powerIntervalFromScaled (477634955131/411159552000:ℚ) (13843184557766,13863946255785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11573236410614131/1000000000000000000:ℚ) (14826467611,14966882523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18643995206065,18697593171063), powerIntervalFromScaled (137202012997/102789888000:ℚ) (18712848271972,18766962973491)⟩,⟨powerIntervalFromScaled (473205214866085869/1000000000000000000:ℚ) (3351990337093,3357296284009), powerIntervalFromScaled (491597661573920619/1000000000000000000:ℚ) (3544006524021,3549330309218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (131/256:ℚ) (2321070330416,2336673250099), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (83437280251/68526592000:ℚ) (15329824459740,15360034525287), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15367303830316,15397761024146)⟩,⟨powerIntervalFromScaled (68701860484432641/500000000000000000:ℚ) (550506912594,552821543101), powerIntervalFromScaled (9396332645244881/62500000000000000:ℚ) (627844083743,630363963535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477634955131/411159552000:ℚ) (13843184557766,13863946255785), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13890244521267,13911294360663)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5630134614267359/500000000000000000:ℚ) (14244426998,14380162994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137202012997/102789888000:ℚ) (18712848271972,18766962973491), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837)⟩,⟨powerIntervalFromScaled (237853051096032641/500000000000000000:ℚ) (3377900785302,3383210048814), powerIntervalFromScaled (30888275299563631/62500000000000000:ℚ) (3571577027231,3576902117986)⟩⟩]))

private theorem secondRRLLLLLChecked : secondRRLLLLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (133/256:ℚ) (2399017703951,2414778698600)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15367303830316,15397761024146), powerIntervalFromScaled (83625168461/68526592000:ℚ) (15404832550606,15435537622972)⟩,⟨powerIntervalFromScaled (683641019845883/5000000000000000:ℚ) (546557728163,548861472251), powerIntervalFromScaled (149743602893665021/1000000000000000000:ℚ) (624200975873,626711511455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13890244521267,13911294360663), powerIntervalFromScaled (159710034671/137053184000:ℚ) (13937390606695,13958729856055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54888634678617/5000000000000000:ℚ) (13725328806,13856862636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837), powerIntervalFromScaled (137667755123/102789888000:ℚ) (18850965041236,18906119839559)⟩,⟨powerIntervalFromScaled (2390908206624883/5000000000000000:ℚ) (3403610510792,3408922780897), powerIntervalFromScaled (496801824552365021/1000000000000000000:ℚ) (3598946842161,3604272924331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (133/256:ℚ) (2399017703951,2414778698600), powerIntervalFromScaled (67/128:ℚ) (2438514464623,2454351089638)⟩ ![
    ⟨⟨powerIntervalFromScaled (83625168461/68526592000:ℚ) (15404832550606,15435537622972), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15442410630041,15473364331902)⟩,⟨powerIntervalFromScaled (68009268516606189/500000000000000000:ℚ) (542418571670,544710861211), powerIntervalFromScaled (149111605733349681/1000000000000000000:ℚ) (620356227211,622856867934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159710034671/137053184000:ℚ) (13937390606695,13958729856055), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13984622836916,14006252766527)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5362828678943811/500000000000000000:ℚ) (13267380107,13395183037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137667755123/102789888000:ℚ) (18850965041236,18906119839559), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18920228823464,18975906988059)⟩,⟨powerIntervalFromScaled (240315893048106189/500000000000000000:ℚ) (3429116971204,3434431946395), powerIntervalFromScaled (499365871349049681/1000000000000000000:ℚ) (3626113324162,3631440092514)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2438514464623,2454351089638), powerIntervalFromScaled (135/256:ℚ) (2478360569821,2494270514976)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15442410630041,15473364331902), powerIntervalFromScaled (83813056671/68526592000:ℚ) (15480038078043,15511241161066)⟩,⟨powerIntervalFromScaled (1056833369537277/7812500000000000:ℚ) (538090620115,540370883622), powerIntervalFromScaled (148445278445528913/1000000000000000000:ℚ) (616310756437,618800948393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13984622836916,14006252766527), powerIntervalFromScaled (96125050579/82231910400:ℚ) (14031941234764,14053863116615)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (328253375366517/31250000000000000:ℚ) (12868950554,12993488750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18920228823464,18975906988059), powerIntervalFromScaled (46044499083/34263296000:ℚ) (18989629589913,19045833336677)⟩,⟨powerIntervalFromScaled (15095515332595983/31250000000000000:ℚ) (3454417653982,3459735041176), powerIntervalFromScaled (501904496006628913/1000000000000000000:ℚ) (3653073858229,3658401016371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (135/256:ℚ) (2478360569821,2494270514976), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (83813056671/68526592000:ℚ) (15480038078043,15511241161066), powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581)⟩,⟨powerIntervalFromScaled (16812069777270121/125000000000000000:ℚ) (533575133067,535842795586), powerIntervalFromScaled (147744568959955651/1000000000000000000:ℚ) (612065559204,614544745104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96125050579/82231910400:ℚ) (14031941234764,14053863116615), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1289140763717379/125000000000000000:ℚ) (12528584324,12650319323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46044499083/34263296000:ℚ) (18989629589913,19045833336677), powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695)⟩,⟨powerIntervalFromScaled (60681963675645121/125000000000000000:ℚ) (3479510076109,3484829590574), powerIntervalFromScaled (504417649671355651/1000000000000000000:ℚ) (3679825858742,3685153119053)⟩⟩]))

private theorem secondRRLLLLRChecked : secondRRLLLLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLLL : SmallRowFastTree := .split secondRRLLLLL secondRRLLLLR

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLLChecked secondRRLLLLRChecked

private def secondRRLLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (137/256:ℚ) (2559102682333,2575152221518)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581), powerIntervalFromScaled (84000944881/68526592000:ℚ) (15555441117392,15587145220558)⟩,⟨powerIntervalFromScaled (66842074767068329/500000000000000000:ℚ) (528873454125,531127937131), powerIntervalFromScaled (36752356382385657/250000000000000000:ℚ) (607621709329,610089328380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822), powerIntervalFromScaled (482120401777/411159552000:ℚ) (14126836624532,14149346233620)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5076379281981671/500000000000000000:ℚ) (12245011598,12364400853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695), powerIntervalFromScaled (1108793915/822319104:ℚ) (19128842232604,19186103803338)⟩,⟨powerIntervalFromScaled (243914698559768329/500000000000000000:ℚ) (3504391783821,3509713149105), powerIntervalFromScaled (126726320951885657/250000000000000000:ℚ) (3706366769194,3711693852754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (137/256:ℚ) (2559102682333,2575152221518), powerIntervalFromScaled (69/128:ℚ) (2599999616873,2616115372513)⟩ ![
    ⟨⟨powerIntervalFromScaled (84000944881/68526592000:ℚ) (15555441117392,15587145220558), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15593216727539,15625172471096)⟩,⟨powerIntervalFromScaled (132837397296281503/1000000000000000000:ℚ) (523987012464,526227733755), powerIntervalFromScaled (146239796725589923/1000000000000000000:ℚ) (602980360031,605435847815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (482120401777/411159552000:ℚ) (14126836624532,14149346233620), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14174413661975,14197219049450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10023051989718497/1000000000000000000:ℚ) (12017159308,12134656812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1108793915/822319104:ℚ) (19128842232604,19186103803338), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19198654187277,19256448005772)⟩,⟨powerIntervalFromScaled (490177508817481503/1000000000000000000:ℚ) (3529060352359,3534383300217), powerIntervalFromScaled (509367350193189923/1000000000000000000:ℚ) (3732694061939,3738020698454)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2599999616873,2616115372513), powerIntervalFromScaled (139/256:ℚ) (2641247750461,2657427297465)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15593216727539,15625172471096), powerIntervalFromScaled (84188833091/68526592000:ℚ) (15631041743854,15663249882287)⟩,⟨powerIntervalFromScaled (26391250769213883/200000000000000000:ℚ) (518917324456,521143698054), powerIntervalFromScaled (145435631433548663/1000000000000000000:ℚ) (598142745249,600585533607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14174413661975,14197219049450), powerIntervalFromScaled (161205183553/137053184000:ℚ) (14222076958090,14245179402722)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1984810542066117/200000000000000000:ℚ) (11844160894,11960217870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19198654187277,19256448005772), powerIntervalFromScaled (139064981501/102789888000:ℚ) (19268603283030,19326931577104)⟩,⟨powerIntervalFromScaled (98499999963973883/200000000000000000:ℚ) (3553513385709,3558837656028), powerIntervalFromScaled (511803800915248663/1000000000000000000:ℚ) (3758805237934,3764131165669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (139/256:ℚ) (2641247750461,2657427297465), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (84188833091/68526592000:ℚ) (15631041743854,15663249882287), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15668916175715,15701377464211)⟩,⟨powerIntervalFromScaled (65520335908060239/500000000000000000:ℚ) (513665995403,515877431451), powerIntervalFromScaled (144596878849363491/1000000000000000000:ℚ) (593110181029,595539697940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161205183553/137053184000:ℚ) (14222076958090,14245179402722), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14269826535565,14293227317816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4927903380139761/500000000000000000:ℚ) (11725364817,11840430466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139064981501/102789888000:ℚ) (19268603283030,19326931577104), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384)⟩,⟨powerIntervalFromScaled (247398412866860239/500000000000000000:ℚ) (3577748516357,3583073857083), powerIntervalFromScaled (514214588366663491/1000000000000000000:ℚ) (3784697826513,3790022792216)⟩⟩]))

private theorem secondRRLLLRLChecked : secondRRLLLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (141/256:ℚ) (2724799439035,2741099180148)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15668916175715,15701377464211), powerIntervalFromScaled (84376721301/68526592000:ℚ) (15706840032492,15739555226943)⟩,⟨powerIntervalFromScaled (32522651031347547/250000000000000000:ℚ) (508234721347,510430626018), powerIntervalFromScaled (143723488474872423/1000000000000000000:ℚ) (587884066980,590299736449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14269826535565,14293227317816), powerIntervalFromScaled (485110699541/411159552000:ℚ) (14317662417059,14341362819079)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2454589972402453/250000000000000000:ℚ) (11660341576,11774863879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384), powerIntervalFromScaled (46510241209/34263296000:ℚ) (19408913054040,19468316994605)⟩,⟨powerIntervalFromScaled (124266985612047547/250000000000000000:ℚ) (3601763405053,3607089572115), powerIntervalFromScaled (516599665241072423/1000000000000000000:ℚ) (3810369385143,3815693143968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (141/256:ℚ) (2724799439035,2741099180148), powerIntervalFromScaled (71/128:ℚ) (2767103899464,2783459986994)⟩ ![
    ⟨⟨powerIntervalFromScaled (84376721301/68526592000:ℚ) (15706840032492,15739555226943), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15744813323546,15777783180545)⟩,⟨powerIntervalFromScaled (64553001987936807/500000000000000000:ℚ) (502625290997,504805066400), powerIntervalFromScaled (28563082022792417/200000000000000000:ℚ) (582465887816,584867129758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (485110699541/411159552000:ℚ) (14317662417059,14341362819079), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14365584625202,14389585930829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4905878783713193/500000000000000000:ℚ) (11648889051,11763315599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46510241209/34263296000:ℚ) (19408913054040,19468316994605), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19479273807291,19539218924701)⟩,⟨powerIntervalFromScaled (249656653065336807/500000000000000000:ℚ) (3625555740573,3630882497810), powerIntervalFromScaled (103791796905912417/200000000000000000:ℚ) (3835817499198,3841139814637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2767103899464,2783459986994), powerIntervalFromScaled (143/256:ℚ) (2809761369897,2826171266090)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15744813323546,15777783180545), powerIntervalFromScaled (84564609511/68526592000:ℚ) (15782836058229,15816061335071)⟩,⟨powerIntervalFromScaled (12808682484889679/100000000000000000:ℚ) (496839587765,499002631857), powerIntervalFromScaled (17734074233555523/125000000000000000:ℚ) (576857214974,579243445105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14365584625202,14389585930829), powerIntervalFromScaled (486605848423/411159552000:ℚ) (14413593182596,14437896677353)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (983604498550321/100000000000000000:ℚ) (11691035996,11805814852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19479273807291,19539218924701), powerIntervalFromScaled (139996465753/102789888000:ℚ) (19549771857612,19610260391550)⟩,⟨powerIntervalFromScaled (50153287322339679/100000000000000000:ℚ) (3649123239504,3654450358584), powerIntervalFromScaled (65161562439543023/125000000000000000:ℚ) (3861039781741,3866360425547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (143/256:ℚ) (2809761369897,2826171266090), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (84564609511/68526592000:ℚ) (15782836058229,15816061335071), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567)⟩,⟨powerIntervalFromScaled (31758255125405219/250000000000000000:ℚ) (490879591916,493025298417), powerIntervalFromScaled (140894990134785207/1000000000000000000:ℚ) (571059708329,573430338054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (486605848423/411159552000:ℚ) (14413593182596,14437896677353), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2472816765419781/250000000000000000:ℚ) (11787043599,11902624162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139996465753/102789888000:ℚ) (19549771857612,19610260391550), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973)⟩,⟨powerIntervalFromScaled (125931650109980219/250000000000000000:ℚ) (3672463646022,3677790906371), powerIntervalFromScaled (523600163775385207/1000000000000000000:ℚ) (3886033873315,3891352625423)⟩⟩]))

private theorem secondRRLLLRRChecked : secondRRLLLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split secondRRLLLRL secondRRLLLRR

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLLRLChecked secondRRLLLRRChecked

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15897201017447,15931197104600)⟩,⟨powerIntervalFromScaled (30252296883746793/250000000000000000:ℚ) (457250288271,459296160860), powerIntervalFromScaled (8982839459552123/62500000000000000:ℚ) (587895676395,590311376700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14558137175860,14583354967973)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3728206468053207/250000000000000000:ℚ) (21472494642,21664237536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532)⟩,⟨powerIntervalFromScaled (125239771833296793/250000000000000000:ℚ) (3643026129979,3648353176625), powerIntervalFromScaled (33314247746627123/62500000000000000:ℚ) (3988672068182,3993980629243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15897201017447,15931197104600), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15973691712813,16008205472823)⟩,⟨powerIntervalFromScaled (118648575248501043/1000000000000000000:ℚ) (444278602724,446285021240), powerIntervalFromScaled (141605893266009947/1000000000000000000:ℚ) (575273762157,577655739831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14558137175860,14583354967973), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15257808910198957/1000000000000000000:ℚ) (22201984219,22399158334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804)⟩,⟨powerIntervalFromScaled (505137491439501043/1000000000000000000:ℚ) (3687499761788,3692826999374), powerIntervalFromScaled (537541569864109947/1000000000000000000:ℚ) (4038108458992,4043410741706)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15973691712813,16008205472823), powerIntervalFromScaled (42611109123/34263296000:ℚ) (16050380406422,16085414885267)⟩,⟨powerIntervalFromScaled (14518568726481149/125000000000000000:ℚ) (430669951396,432634387218), powerIntervalFromScaled (139346427315284221/1000000000000000000:ℚ) (561914135633,564259981739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14752072755823,14778527710350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1965927716843851/125000000000000000:ℚ) (23207274411,23411876117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309)⟩,⟨powerIntervalFromScaled (63651458861231149/125000000000000000:ℚ) (3731027616446,3736354289243), powerIntervalFromScaled (541951058219484221/1000000000000000000:ℚ) (4086589566989,4091884842136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (42611109123/34263296000:ℚ) (16050380406422,16085414885267), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819)⟩,⟨powerIntervalFromScaled (113508754951692849/1000000000000000000:ℚ) (416446310716,418366199026), powerIntervalFromScaled (1095573192619857/8000000000000000:ℚ) (547833813099,550141079388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14752072755823,14778527710350), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16322010108207151/1000000000000000000:ℚ) (24500053125,24714113573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671)⟩,⟨powerIntervalFromScaled (513181292865192849/1000000000000000000:ℚ) (3773593053589,3778918463381), powerIntervalFromScaled (4370048558101457/8000000000000000:ℚ) (4134097686397,4139385287265)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819), powerIntervalFromScaled (42798997333/34263296000:ℚ) (16204352085456,16240437162222)⟩,⟨powerIntervalFromScaled (55364419192459141/500000000000000000:ℚ) (401631629265,403504368685), powerIntervalFromScaled (67203089219747303/500000000000000000:ℚ) (533051426578,535317624054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087), powerIntervalFromScaled (82471527879/68526592000:ℚ) (14947392799665,14975105699674)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8520957917490859/500000000000000000:ℚ) (26094557956,26320148290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20334323094370,20400937872618)⟩,⟨powerIntervalFromScaled (258523014232659141/500000000000000000:ℚ) (3815179853185,3820503357966), powerIntervalFromScaled (275228124739547303/500000000000000000:ℚ) (4180615527006,4185894848122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (42798997333/34263296000:ℚ) (16204352085456,16240437162222), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16281635219083,16318250186074)⟩,⟨powerIntervalFromScaled (2695211293051121/25000000000000000:ℚ) (386251957447,388074910010), powerIntervalFromScaled (32931159873523109/250000000000000000:ℚ) (517587306654,519809904303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (14947392799665,14975105699674), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (447186921426379/25000000000000000:ℚ) (28007359464,28246594561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20334323094370,20400937872618), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993)⟩,⟨powerIntervalFromScaled (13020138815336121/25000000000000000:ℚ) (3855772210283,3861093222951), powerIntervalFromScaled (138637811621498109/250000000000000000:ℚ) (4226126209040,4231396704876)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16281635219083,16318250186074), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811)⟩,⟨powerIntervalFromScaled (93796750640818643/1000000000000000000:ℚ) (315167636946,316748308530), powerIntervalFromScaled (68361621668930901/500000000000000000:ℚ) (546528760679,548832424762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629), powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29809527080681357/1000000000000000000:ℚ) (59059928089,59500137547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983)⟩,⟨powerIntervalFromScaled (513509044230218643/1000000000000000000:ℚ) (3777114265665,3782439539754), powerIntervalFromScaled (286605339377530901/500000000000000000:ℚ) (4435456877910,4440677765005)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16592751437083,16631516702969)⟩,⟨powerIntervalFromScaled (86927543653121219/1000000000000000000:ℚ) (282026458421,283486489170), powerIntervalFromScaled (130691809828655381/1000000000000000000:ℚ) (511669532383,513875269040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32454915194478781/1000000000000000000:ℚ) (66870507047,67356826244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821)⟩,⟨powerIntervalFromScaled (520176160923121219/1000000000000000000:ℚ) (3848967097592,3854288571370), powerIntervalFromScaled (580983914513855381/1000000000000000000:ℚ) (4523597694261,4528793377025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16592751437083,16631516702969), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16749500785619,16789359721225)⟩,⟨powerIntervalFromScaled (79489683639108547/1000000000000000000:ℚ) (247480814935,248809046526), powerIntervalFromScaled (31022571072374857/250000000000000000:ℚ) (474357115879,476454205458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35609531250491453/1000000000000000000:ℚ) (76574693858,77116464148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812)⟩,⟨powerIntervalFromScaled (526416029321008547/1000000000000000000:ℚ) (3916601065889,3921917188460), powerIntervalFromScaled (147082774162049857/250000000000000000:ℚ) (4607408684947,4612578096297)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16749500785619,16789359721225), powerIntervalFromScaled (21822247139/17131648000:ℚ) (16907045075006,16948010086011)⟩,⟨powerIntervalFromScaled (3574028448831631/50000000000000000:ℚ) (211916141564,213101332969), powerIntervalFromScaled (29228957638399547/250000000000000000:ℚ) (434832356761,436809698969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1963794732593369/50000000000000000:ℚ) (88360450930,88967174048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554)⟩,⟨powerIntervalFromScaled (26611311563496631/50000000000000000:ℚ) (3979911003815,3985220585353), powerIntervalFromScaled (148812396351974547/250000000000000000:ℚ) (4686771742237,4691914242718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (21822247139/17131648000:ℚ) (16907045075006,16948010086011), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530)⟩,⟨powerIntervalFromScaled (6289764990569933/100000000000000000:ℚ) (175796298741,176827289506), powerIntervalFromScaled (13645708706963953/125000000000000000:ℚ) (393375928081,395222050689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4345647342320067/100000000000000000:ℚ) (102430623379,103111909146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094)⟩,⟨powerIntervalFromScaled (53760439940069933/100000000000000000:ℚ) (4038797969684,4044100158614), powerIntervalFromScaled (75217099639013953/125000000000000000:ℚ) (4761574805269,4766690160794)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17384453410330,17428811520550)⟩,⟨powerIntervalFromScaled (14043426955644659/500000000000000000:ℚ) (54141160842,54551571685), powerIntervalFromScaled (29236173311578077/250000000000000000:ℚ) (434989179708,436967007043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36902629410655341/500000000000000000:ℚ) (222059089768,223285901358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939)⟩,⟨powerIntervalFromScaled (258448321262194659/500000000000000000:ℚ) (3813569703874,3818893294666), powerIntervalFromScaled (159606157946303077/250000000000000000:ℚ) (5191566321256,5196493453773)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17384453410330,17428811520550), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (419102751272453/62500000000000000:ℚ) (6680364651,6751415709), powerIntervalFromScaled (789628863126859/8000000000000000:ℚ) (339540846098,341206976725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5380194622008797/62500000000000000:ℚ) (278033262666,279478387949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (32759255417547453/62500000000000000:ℚ) (3891975843613,3897294111720), powerIntervalFromScaled (5197379149172459/8000000000000000:ℚ) (5325721770135,5330579425001)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111225221488358421/1000000000000000000:ℚ) (404264512995,406145688914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31819295602024007/200000000000000000:ℚ) (681965192299,684620368394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312)⟩,⟨powerIntervalFromScaled (94198866972475993/200000000000000000:ℚ) (3329136992945,3334439774075), powerIntervalFromScaled (722917884814058421/1000000000000000000:ℚ) (6225195722089,6229466887668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135618088667066567/1000000000000000000:ℚ) (540087328147,542373146137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199656388170866567/1000000000000000000:ℚ) (950239494474,953481357101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200)⟩,⟨powerIntervalFromScaled (471147699961933433/1000000000000000000:ℚ) (3330720699205,3336023707024), powerIntervalFromScaled (147669023681341847/200000000000000000:ℚ) (6420213309241,6424331512526)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176303848048212769/500000000000000000:ℚ) (2181074452613,2185885802084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (198136224183762769/500000000000000000:ℚ) (2586649598703,2591715942976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (158287708361587231/500000000000000000:ℚ) (1863298106508,1867834024644), powerIntervalFromScaled (6906975357184621/7812500000000000:ℚ) (8353000734072,8355176286501)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T31Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T31Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T31Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T31Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T31Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T31Pack4Fast.wy smallRowParametersB7T31Pack4Fast.wz smallRowParametersB7T31Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T32Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9175636273129/8000000000000:ℚ),(4783716273129/8000000000000:ℚ),(-6751/20000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445)⟩,⟨powerIntervalFromScaled (78435435335037231/500000000000000000:ℚ) (668073855145,670694919563), powerIntervalFromScaled (968227979660758421/1000000000000000000:ℚ) (9539282412470,9539933518107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (273875517/1070728000:ℚ) (511876781117,518903607234)⟩,⟨powerIntervalFromScaled (25593839055737231/500000000000000000:ℚ) (130110033843,130930094356), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (85843723/377904000:ℚ) (395178202428,401078803647)⟩,⟨powerIntervalFromScaled (19758910121287231/500000000000000000:ℚ) (89156662422,89767687416), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445), powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771)⟩,⟨powerIntervalFromScaled (34007821700303703/62500000000000000:ℚ) (4110560158727,4115851661055), powerIntervalFromScaled (41481825442917299/40000000000000000:ℚ) (10544951749679,10545762634641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (511876781117,518903607234), powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011)⟩,⟨powerIntervalFromScaled (32833290124666203/62500000000000000:ℚ) (3904831581349,3910148757402), powerIntervalFromScaled (37229061010073299/40000000000000000:ℚ) (9004391957361,9005758533359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (395178202428,401078803647), powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986)⟩,⟨powerIntervalFromScaled (32727185630547453/62500000000000000:ℚ) (3886411246480,3891729968240), powerIntervalFromScaled (36757761795725299/40000000000000000:ℚ) (8838357971608,8839937419364)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771), powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805)⟩,⟨powerIntervalFromScaled (435767906269070029/500000000000000000:ℚ) (8180256353174,8182634349622), powerIntervalFromScaled (546813733062485033/500000000000000000:ℚ) (11394608626275,11396764621995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011), powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092)⟩,⟨powerIntervalFromScaled (430555474654720029/500000000000000000:ℚ) (8037711885799,8040252968291), powerIntervalFromScaled (537258302774485033/500000000000000000:ℚ) (11105320112351,11107007445646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986), powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027)⟩,⟨powerIntervalFromScaled (417047777957970029/500000000000000000:ℚ) (7672020023892,7674962626071), powerIntervalFromScaled (536384475371235033/500000000000000000:ℚ) (11078982151666,11080627355123)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805), powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340)⟩,⟨powerIntervalFromScaled (263545217907473149/250000000000000000:ℚ) (10800072224813,10801276907580), powerIntervalFromScaled (1092920818672692897/1000000000000000000:ℚ) (11383870239225,11386008645990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092), powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869)⟩,⟨powerIntervalFromScaled (260455677969248149/250000000000000000:ℚ) (10615883014839,10616802497636), powerIntervalFromScaled (1082666248232392897/1000000000000000000:ℚ) (11228398256616,11230283662324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027), powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892)⟩,⟨powerIntervalFromScaled (250671352818673149/250000000000000000:ℚ) (10039196628545,10039253541655), powerIntervalFromScaled (1055968033973092897/1000000000000000000:ℚ) (10826790901387,10828037336062)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340), powerIntervalFromScaled (80847089/428291200:ℚ) (263947172861,268384705075)⟩,⟨powerIntervalFromScaled (1071025016051158733/1000000000000000000:ℚ) (11052719866958,11054323152117), powerIntervalFromScaled (68154990828795651/62500000000000000:ℚ) (11346801238955,11348879041572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869), powerIntervalFromScaled (1154074879/5139494400:ℚ) (385357332810,391156445988)⟩,⟨powerIntervalFromScaled (1058747841959858733/1000000000000000000:ℚ) (10868391196991,10869702828734), powerIntervalFromScaled (67392307705864401/62500000000000000:ℚ) (11162056456298,11163834852001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892), powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568)⟩,⟨powerIntervalFromScaled (1012827365301858733/1000000000000000000:ℚ) (10187664012625,10187938505484), powerIntervalFromScaled (64969001552601901/62500000000000000:ℚ) (10581435870287,10582302527305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (263947172861,268384705075), powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515)⟩,⟨powerIntervalFromScaled (534873738715528237/500000000000000000:ℚ) (11033493582872,11035066237592), powerIntervalFromScaled (1089176651832015971/1000000000000000000:ℚ) (11327026129626,11329071673760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (385357332810,391156445988), powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502)⟩,⟨powerIntervalFromScaled (529152043316178237/500000000000000000:ℚ) (10861746959065,10863048162254), powerIntervalFromScaled (1077035635837115971/1000000000000000000:ℚ) (11143317638395,11145065911706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359)⟩,⟨powerIntervalFromScaled (502557977223328237/500000000000000000:ℚ) (10074714711139,10074823387978), powerIntervalFromScaled (1031495621176015971/1000000000000000000:ℚ) (10462731729733,10463417600325)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515), powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170)⟩,⟨powerIntervalFromScaled (1049159849905270289/1000000000000000000:ℚ) (10725117475854,10726205543518), powerIntervalFromScaled (543860413660041827/500000000000000000:ℚ) (11304947910440,11306957498312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502), powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158)⟩,⟨powerIntervalFromScaled (1041766235606470289/1000000000000000000:ℚ) (10615043567340,10615961760887), powerIntervalFromScaled (538194821131691827/500000000000000000:ℚ) (11133569459145,11135302080472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1414632981216,1427380990392)⟩,⟨powerIntervalFromScaled (972578631883070289/1000000000000000000:ℚ) (9601964149990,9602528527093), powerIntervalFromScaled (511796339164291827/500000000000000000:ℚ) (10346004475150,10346514476073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (531177952178862769/500000000000000000:ℚ) (10922461213451,10923857930412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (527509386420962769/500000000000000000:ℚ) (10812596544005,10813820785953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1414632981216,1427380990392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325)⟩,⟨powerIntervalFromScaled (186939536150377817/200000000000000000:ℚ) (9060571105242,9061864648170), powerIntervalFromScaled (493113350939312769/500000000000000000:ℚ) (9799435724382,9799723025490)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963)⟩,⟨powerIntervalFromScaled (9236689617037/10000000000000:ℚ) (8904822503901,8906317274007), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015)⟩,⟨powerIntervalFromScaled (1898237611197/2000000000000:ℚ) (9265507931519,9266530811405), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535)⟩,⟨powerIntervalFromScaled (1640022831493/2000000000000:ℚ) (7483513835447,7486653643653), powerIntervalFromScaled (951269708816429711/1000000000000000000:ℚ) (9296197845754,9297179625515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963), powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699)⟩,⟨powerIntervalFromScaled (797145721611984029/1000000000000000000:ℚ) (7180644013134,7184086218857), powerIntervalFromScaled (245210141957851851/250000000000000000:ℚ) (9721353242424,9721750796336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412)⟩,⟨powerIntervalFromScaled (863079520640684029/1000000000000000000:ℚ) (8064568583889,8067079216876), powerIntervalFromScaled (251553369787501851/250000000000000000:ℚ) (10090766012643,10090898142159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648)⟩,⟨powerIntervalFromScaled (683860572917084029/1000000000000000000:ℚ) (5740051022152,5744663762006), powerIntervalFromScaled (219340184391926851/250000000000000000:ℚ) (8260246968112,8262531870094)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699), powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822)⟩,⟨powerIntervalFromScaled (331009831584964967/500000000000000000:ℚ) (5474228375953,5479003425559), powerIntervalFromScaled (7194847126223279/7812500000000000:ℚ) (8866421617692,8867965399384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728)⟩,⟨powerIntervalFromScaled (392125800439664967/500000000000000000:ℚ) (7011603606988,7015206607622), powerIntervalFromScaled (3854768246566327/3906250000000000:ℚ) (9808058519224,9808333589654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105)⟩,⟨powerIntervalFromScaled (273292657170814967/500000000000000000:ℚ) (4137738202223,4143025182317), powerIntervalFromScaled (3154747795578827/3906250000000000:ℚ) (7318831670799,7322138149285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (260749783964435329/500000000000000000:ℚ) (3863280441564,3868600925314), powerIntervalFromScaled (429626065128329971/500000000000000000:ℚ) (8012378465996,8014948152061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743)⟩,⟨powerIntervalFromScaled (358238486595685329/500000000000000000:ℚ) (6144338839574,6148670850304), powerIntervalFromScaled (490803200600379971/500000000000000000:ℚ) (9732443464240,9732825413761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144)⟩,⟨powerIntervalFromScaled (205933344675635329/500000000000000000:ℚ) (2736687319048,2741823815788), powerIntervalFromScaled (371789505903329971/500000000000000000:ℚ) (6486805349604,6490869346309)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748)⟩,⟨powerIntervalFromScaled (15087429979870701/40000000000000000:ℚ) (2406686150788,2411651654172), powerIntervalFromScaled (796289114325881357/1000000000000000000:ℚ) (7169374649224,7172827755106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332)⟩,⟨powerIntervalFromScaled (26475651613534701/40000000000000000:ℚ) (5472677756363,5477453698866), powerIntervalFromScaled (991761404297681357/1000000000000000000:ℚ) (9879876966679,9880049744290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858)⟩,⟨powerIntervalFromScaled (11249354535430701/40000000000000000:ℚ) (1567406777217,1571615612433), powerIntervalFromScaled (686268480802681357/1000000000000000000:ℚ) (5769599802725,5774193385368)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973)⟩,⟨powerIntervalFromScaled (386292776970944619/1000000000000000000:ℚ) (2492043208588,2497058884498), powerIntervalFromScaled (62845172879550067/100000000000000000:ℚ) (5073523529456,5078507652068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626)⟩,⟨powerIntervalFromScaled (723095551805644619/1000000000000000000:ℚ) (6227430811542,6231700273547), powerIntervalFromScaled (91425987953500067/100000000000000000:ℚ) (8772621949791,8774284436562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12306452528016,12318228039588)⟩,⟨powerIntervalFromScaled (300637056509444619/1000000000000000000:ℚ) (1727862206594,1732257577199), powerIntervalFromScaled (53295419448870067/100000000000000000:ℚ) (3987865686590,3993174342741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973), powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737)⟩,⟨powerIntervalFromScaled (80502162083746923/250000000000000000:ℚ) (1910197982049,1914779191212), powerIntervalFromScaled (36643103453746297/62500000000000000:ℚ) (4584072825700,4589249775193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642)⟩,⟨powerIntervalFromScaled (178869164936121923/250000000000000000:ℚ) (6131811213334,6136152514007), powerIntervalFromScaled (57697742337840047/62500000000000000:ℚ) (8897710080784,8899213946664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12306452528016,12318228039588), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038)⟩,⟨powerIntervalFromScaled (62220655376221923/250000000000000000:ℚ) (1311146009940,1315006388716), powerIntervalFromScaled (31318402763190047/62500000000000000:ℚ) (3644464156579,3649791221639)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286)⟩,⟨powerIntervalFromScaled (257249881188541579/1000000000000000000:ℚ) (1376034937181,1379989903424), powerIntervalFromScaled (108796074015184007/200000000000000000:ℚ) (4108962532903,4114254292991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461)⟩,⟨powerIntervalFromScaled (711922589471041579/1000000000000000000:ℚ) (6087366405261,6091740365191), powerIntervalFromScaled (187251101930704007/200000000000000000:ℚ) (9082639482056,9083904198137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15280948566920,15310836997494)⟩,⟨powerIntervalFromScaled (198920751767741579/1000000000000000000:ℚ) (945129228498,948361056896), powerIntervalFromScaled (94257504328404007/200000000000000000:ℚ) (3332164758012,3337467971581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286), powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171)⟩,⟨powerIntervalFromScaled (38414396639238153/200000000000000000:ℚ) (897972648145,901109963206), powerIntervalFromScaled (501557740686566567/1000000000000000000:ℚ) (3649387556506,3654714678393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782)⟩,⟨powerIntervalFromScaled (142429597767018153/200000000000000000:ℚ) (6090182067547,6094553972337), powerIntervalFromScaled (953701070322066567/1000000000000000000:ℚ) (9330927969208,9331863061599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15280948566920,15310836997494), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797)⟩,⟨powerIntervalFromScaled (30168283306718153/200000000000000000:ℚ) (630897298366,633424985723), powerIntervalFromScaled (443604389379766567/1000000000000000000:ℚ) (3050149344491,3055394683428)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171), powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547)⟩,⟨powerIntervalFromScaled (3953882741958391/31250000000000000:ℚ) (488010262039,490147584305), powerIntervalFromScaled (91810924906669283/200000000000000000:ℚ) (3206575680387,3211857570194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782), powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008)⟩,⟨powerIntervalFromScaled (11197567792133883/15625000000000000:ℚ) (6146435662591,6150766114798), powerIntervalFromScaled (195194578955789283/200000000000000000:ℚ) (9650956608749,9651452786368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993)⟩,⟨powerIntervalFromScaled (3272701521814641/31250000000000000:ℚ) (370228164215,371998298314), powerIntervalFromScaled (83621999152089283/200000000000000000:ℚ) (2797499816102,2802661317007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (208250285169462769/500000000000000000:ℚ) (2781783010784,2786938234514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (501376123144712769/500000000000000000:ℚ) (10040172776341,10040231109646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (197432084788712769/500000000000000000:ℚ) (2573231966174,2578291433560)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T32Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T32Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (287403786161662769/500000000000000000:ℚ) (4453519389411,4458735316226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2671034601804,2687258372085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231), powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12219738468793299/40000000000000000:ℚ) (1768787316981,1773226725665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2671034601804,2687258372085), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (9517176254166203/62500000000000000:ℚ) (639674464667,642224477631), powerIntervalFromScaled (24469308173921299/40000000000000000:ℚ) (4877564659952,4882634572454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (4723394428584953/62500000000000000:ℚ) (229877224447,231135655537), powerIntervalFromScaled (23209691392905299/40000000000000000:ℚ) (4515164759954,4520362962413)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273)⟩,⟨powerIntervalFromScaled (34585456795670029/500000000000000000:ℚ) (201988224518,203131994928), powerIntervalFromScaled (135185588738014671/500000000000000000:ℚ) (1479758992936,1483856027192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556)⟩,⟨powerIntervalFromScaled (223832896281520029/500000000000000000:ℚ) (3091029694558,3096285682886), powerIntervalFromScaled (312549841041564671/500000000000000000:ℚ) (5034040291721,5039042594480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752)⟩,⟨powerIntervalFromScaled (171543980071720029/500000000000000000:ℚ) (2095591458536,2100335749444), powerIntervalFromScaled (274181210337214671/500000000000000000:ℚ) (4157405424716,4162688971150)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646)⟩,⟨powerIntervalFromScaled (278320618305899/1953125000000000:ℚ) (580588586904,582984812946), powerIntervalFromScaled (231226445648279289/1000000000000000000:ℚ) (1177517115520,1181167768470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542)⟩,⟨powerIntervalFromScaled (2083107734308673/3906250000000000:ℚ) (3991379160802,3996687400910), powerIntervalFromScaled (610597181885779289/1000000000000000000:ℚ) (4864344072832,4869419368218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977)⟩,⟨powerIntervalFromScaled (12919038423110009/31250000000000000:ℚ) (2751673083153,2756815921543), powerIntervalFromScaled (505891384350579289/1000000000000000000:ℚ) (3695542072843,3700869261812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995)⟩,⟨powerIntervalFromScaled (142123125464978597/1000000000000000000:ℚ) (578345919371,580736141754), powerIntervalFromScaled (111221538232885033/500000000000000000:ℚ) (1112751289429,1116292528792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (545235810866078597/1000000000000000000:ℚ) (4122822924609,4128112418585), powerIntervalFromScaled (307114412806935033/500000000000000000:ℚ) (4906666092778,4911723973941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (409171500691778597/1000000000000000000:ℚ) (2710565638453,2715690796664), powerIntervalFromScaled (247086762062735033/500000000000000000:ℚ) (3571166566374,3576491639957)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119)⟩,⟨powerIntervalFromScaled (38559229037998149/250000000000000000:ℚ) (651750802215,654331247471), powerIntervalFromScaled (191901105240211463/1000000000000000000:ℚ) (896805850330,899940782077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537)⟩,⟨powerIntervalFromScaled (140884776902548149/250000000000000000:ℚ) (4326557906912,4331806429219), powerIntervalFromScaled (596162582883611463/1000000000000000000:ℚ) (4697276770414,4702415562381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056)⟩,⟨powerIntervalFromScaled (104758157614573149/250000000000000000:ℚ) (2806522370351,2811687416998), powerIntervalFromScaled (459837408048311463/1000000000000000000:ℚ) (3214566454937,3219849910679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297)⟩,⟨powerIntervalFromScaled (72684763210316077/500000000000000000:ℚ) (597745624617,600187367961), powerIntervalFromScaled (180950981871392897/1000000000000000000:ℚ) (823044145800,826023817099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017)⟩,⟨powerIntervalFromScaled (280437469074316077/500000000000000000:ℚ) (4296710535047,4301965943497), powerIntervalFromScaled (591472675379192897/1000000000000000000:ℚ) (4643393221458,4648550673988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444)⟩,⟨powerIntervalFromScaled (203848193552966077/500000000000000000:ℚ) (2696302391496,2701421204917), powerIntervalFromScaled (446665125876292897/1000000000000000000:ℚ) (3080941477721,3086194911187)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9636604776941,9638241204643)⟩,⟨powerIntervalFromScaled (134039366094358733/1000000000000000000:ℚ) (530927595213,533187843715), powerIntervalFromScaled (10474904339264401/62500000000000000:ℚ) (735852564390,738636255191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937)⟩,⟨powerIntervalFromScaled (555761564964958733/1000000000000000000:ℚ) (4239607088605,4244874833805), powerIntervalFromScaled (36524691604333151/62500000000000000:ℚ) (4562449112360,4567632893547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7030460869073,7041832726814)⟩,⟨powerIntervalFromScaled (393680213877258733/1000000000000000000:ℚ) (2561968660152,2567022276618), powerIntervalFromScaled (26929520048145651/62500000000000000:ℚ) (2923113271509,2928320407064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9636604776941,9638241204643), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692)⟩,⟨powerIntervalFromScaled (60150938956678237/500000000000000000:ℚ) (453351238126,455385308392), powerIntervalFromScaled (151910891424015971/1000000000000000000:ℚ) (637442396983,639986749119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570)⟩,⟨powerIntervalFromScaled (274127143462778237/500000000000000000:ℚ) (4156207868945,4161491628314), powerIntervalFromScaled (574996921377915971/1000000000000000000:ℚ) (4455662657494,4460877988688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7030460869073,7041832726814), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565)⟩,⟨powerIntervalFromScaled (188519301863028237/500000000000000000:ℚ) (2405314724554,2410279386450), powerIntervalFromScaled (412525282210815971/1000000000000000000:ℚ) (2743082384513,2748221601998)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10351897825753,10353547810021)⟩,⟨powerIntervalFromScaled (79961949920170289/1000000000000000000:ℚ) (249631667902,250968300499), powerIntervalFromScaled (68883211152191827/500000000000000000:ℚ) (552631022123,554951490982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950)⟩,⟨powerIntervalFromScaled (520579487727270289/1000000000000000000:ℚ) (3853327513732,3858648694052), powerIntervalFromScaled (283578132354241827/500000000000000000:ℚ) (4367186000837,4372424671441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342)⟩,⟨powerIntervalFromScaled (330397384388070289/1000000000000000000:ℚ) (1983327716034,1987976233035), powerIntervalFromScaled (197750584184991827/500000000000000000:ℚ) (2579298361409,2584360950495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10351897825753,10353547810021), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (8047810548277817/200000000000000000:ℚ) (91543661239,92167521394), powerIntervalFromScaled (46250108712462769/500000000000000000:ℚ) (308823857037,310381844910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (267187615499912769/500000000000000000:ℚ) (4003408227107,4008715008948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (56712846572157817/200000000000000000:ℚ) (1586416053600,1590648185325), powerIntervalFromScaled (171823071596462769/500000000000000000:ℚ) (2100573875165,2105322211249)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9288673917/156250000000:ℚ) (161889373086,162858224629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250)⟩,⟨powerIntervalFromScaled (16789895411/40000000000:ℚ) (2813518339517,2818686106576), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193)⟩,⟨powerIntervalFromScaled (1670292392807/10000000000000:ℚ) (732204454009,734979630043), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (707778111548149/250000000000000000:ℚ) (1895587383,1919243638), powerIntervalFromScaled (154786055800715971/1000000000000000000:ℚ) (655143392980,657732328876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (350460128721484029/1000000000000000000:ℚ) (2161696206563,2166492786677), powerIntervalFromScaled (119138976242101851/250000000000000000:ℚ) (3386719484077,3392029810681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (50870463344584029/1000000000000000000:ℚ) (128933845102,129748197285), powerIntervalFromScaled (55722375390226851/250000000000000000:ℚ) (1116015123343,1119562004688)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830)⟩,⟨powerIntervalFromScaled (75004367589578597/1000000000000000000:ℚ) (227349110990,228597360340), powerIntervalFromScaled (83805753665435033/500000000000000000:ℚ) (735936189328,738720075003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473)⟩,⟨powerIntervalFromScaled (175379215202414967/500000000000000000:ℚ) (2164384622309,2169183266408), powerIntervalFromScaled (429569399960021403/1000000000000000000:ℚ) (2910209646573,2915412460241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802)⟩,⟨powerIntervalFromScaled (13078654035964967/500000000000000000:ℚ) (48794767562,49172048181), powerIntervalFromScaled (129545267548421403/1000000000000000000:ℚ) (505125421856,507312397258)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115)⟩,⟨powerIntervalFromScaled (54768874380470643/500000000000000000:ℚ) (395336113867,397188578792), powerIntervalFromScaled (161491531750779289/1000000000000000000:ℚ) (697014489546,699706157833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8529256827111,8535483220531)⟩,⟨powerIntervalFromScaled (363464570107620711/1000000000000000000:ℚ) (2279869808972,2284752626629), powerIntervalFromScaled (203839589335329357/500000000000000000:ℚ) (2696136138905,2701254877729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11900748061549,11910295311066)⟩,⟨powerIntervalFromScaled (25983361054120711/1000000000000000000:ℚ) (48321474696,48695782642), powerIntervalFromScaled (41571710631129357/500000000000000000:ℚ) (264272958123,265666074294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033)⟩,⟨powerIntervalFromScaled (1789997167131567/15625000000000000:ℚ) (422091549636,424029201548), powerIntervalFromScaled (42367036770767929/250000000000000000:ℚ) (747875200348,750686767256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8529256827111,8535483220531), powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746)⟩,⟨powerIntervalFromScaled (90522556011407071/250000000000000000:ℚ) (2267287371171,2272161436979), powerIntervalFromScaled (12780956417239991/31250000000000000:ℚ) (2708815238821,2713939624253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11900748061549,11910295311066), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420)⟩,⟨powerIntervalFromScaled (2869593669557071/250000000000000000:ℚ) (14649272703,14788266768), powerIntervalFromScaled (2245046309621241/31250000000000000:ℚ) (213481026864,214672684751)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045)⟩,⟨powerIntervalFromScaled (130557190923955743/1000000000000000000:ℚ) (510899793084,513103329315), powerIntervalFromScaled (80462248369414671/500000000000000000:ℚ) (693442174687,696125223716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8861738022257,8866651639795)⟩,⟨powerIntervalFromScaled (186970514393085329/500000000000000000:ℚ) (2376502066073,2381448786142), powerIntervalFromScaled (399334479011244257/1000000000000000000:ℚ) (2615899490252,2620980477297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12426916016551,12439365180176)⟩,⟨powerIntervalFromScaled (8334837374035329/500000000000000000:ℚ) (25266128756,25485747000), powerIntervalFromScaled (49332820414144257/1000000000000000000:ℚ) (123280516547,124067211459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204)⟩,⟨powerIntervalFromScaled (32965324603831503/250000000000000000:ℚ) (518371923990,520596749783), powerIntervalFromScaled (163055004843029533/1000000000000000000:ℚ) (706894286972,709609655295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8861738022257,8866651639795), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8974095725462,8978552714048)⟩,⟨powerIntervalFromScaled (375121677972570467/1000000000000000000:ℚ) (2387471169464,2392424779360), powerIntervalFromScaled (100300963878893497/250000000000000000:ℚ) (2633807542275,2638897260223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12426916016551,12439365180176), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358)⟩,⟨powerIntervalFromScaled (11127909641570467/1000000000000000000:ℚ) (14000493868,14134258694), powerIntervalFromScaled (11171514021543497/250000000000000000:ℚ) (106691908879,107395202782)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139)⟩,⟨powerIntervalFromScaled (66322067705035021/500000000000000000:ℚ) (522873743099,525111319856), powerIntervalFromScaled (164667246458525311/1000000000000000000:ℚ) (717128078435,719867784812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8974095725462,8978552714048), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9087220079484,9091210830946)⟩,⟨powerIntervalFromScaled (376824588960774689/1000000000000000000:ℚ) (2403320506945,2408283943195), powerIntervalFromScaled (201798193104464979/500000000000000000:ℚ) (2656783397245,2661884058850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12784522011729,12799002646401)⟩,⟨powerIntervalFromScaled (6045407415274689/1000000000000000000:ℚ) (5741707261,5804046509), powerIntervalFromScaled (20251216396514979/500000000000000000:ℚ) (92420291903,93048842939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942)⟩,⟨powerIntervalFromScaled (132901903062536277/1000000000000000000:ℚ) (524358758903,526600529463), powerIntervalFromScaled (82878525392791929/500000000000000000:ℚ) (724071899842,726827999234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9087220079484,9091210830946), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383)⟩,⟨powerIntervalFromScaled (189526962535158071/500000000000000000:ℚ) (2424119318459,2429095420205), powerIntervalFromScaled (406515852353663723/1000000000000000000:ℚ) (2684904617736,2690018282540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12784522011729,12799002646401), powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992)⟩,⟨powerIntervalFromScaled (713121304708071/500000000000000000:ℚ) (696244530,705955847), powerIntervalFromScaled (36785659129163723/1000000000000000000:ℚ) (80297294358,80859847762)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186)⟩,⟨powerIntervalFromScaled (132630919257792873/1000000000000000000:ℚ) (522797639819,525035001490), powerIntervalFromScaled (2598755912946493/15625000000000000:ℚ) (727669476158,730434030686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9315771909793,9318801148743)⟩,⟨powerIntervalFromScaled (11931678697366389/31250000000000000:ℚ) (2449945254955,2454936724109), powerIntervalFromScaled (409965918618407127/1000000000000000000:ℚ) (2718256894847,2723385429267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33539327544307127/1000000000000000000:ℚ) (70159471640,70664800249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950)⟩,⟨powerIntervalFromScaled (131827611071851899/1000000000000000000:ℚ) (518178475720,520402752322), powerIntervalFromScaled (83176656323968937/500000000000000000:ℚ) (727879977762,730645026218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9315771909793,9318801148743), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933)⟩,⟨powerIntervalFromScaled (192553939076881063/500000000000000000:ℚ) (2480884535545,2485893896116), powerIntervalFromScaled (413950140615548101/1000000000000000000:ℚ) (2756934139461,2762079176163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30766921874448101/1000000000000000000:ℚ) (61851265135,62308116259)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838)⟩,⟨powerIntervalFromScaled (65244253980489563/500000000000000000:ℚ) (510507210681,512709624003), powerIntervalFromScaled (165852051480537229/1000000000000000000:ℚ) (724678207894,727435734063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9547399815844,9549428470427)⟩,⟨powerIntervalFromScaled (388940199360562771/1000000000000000000:ℚ) (2517032052834,2522061609454), powerIntervalFromScaled (209235985855160437/500000000000000000:ℚ) (2801038529350,2806201425936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14235912072860437/500000000000000000:ℚ) (55228630650,55645683583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (64305117791720029/500000000000000000:ℚ) (499808260399,501979901552), powerIntervalFromScaled (164812900617387371/1000000000000000000:ℚ) (718054909138,720796809202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9547399815844,9549428470427), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (393314369153312629/1000000000000000000:ℚ) (2558491429243,2563543224932), powerIntervalFromScaled (211767384598479971/500000000000000000:ℚ) (2850680515026,2855862312089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13328660372429971/500000000000000000:ℚ) (50163324617,50549163531)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581)⟩,⟨powerIntervalFromScaled (13532623199907621/125000000000000000:ℚ) (388622719856,390453404106), powerIntervalFromScaled (7134919063461299/40000000000000000:ℚ) (805970989148,808913386998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605)⟩,⟨powerIntervalFromScaled (15457447192442701/40000000000000000:ℚ) (2493394762599,2498411198512), powerIntervalFromScaled (55883790562204879/125000000000000000:ℚ) (3085025232396,3090279705832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5406891576542379/125000000000000000:ℚ) (101738087286,102415772250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567)⟩,⟨powerIntervalFromScaled (25130226270305219/250000000000000000:ℚ) (348711851988,350409470551), powerIntervalFromScaled (43433468382610657/250000000000000000:ℚ) (775534037518,778408678168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819)⟩,⟨powerIntervalFromScaled (99427067861089343/250000000000000000:ℚ) (2600352305703,2605425568973), powerIntervalFromScaled (115297072308694781/250000000000000000:ℚ) (3228371203797,3233657297133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10829000754219781/250000000000000000:ℚ) (101947302083,102626075569)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819)⟩,⟨powerIntervalFromScaled (90561538897992849/1000000000000000000:ℚ) (299414432833,300938425326), powerIntervalFromScaled (10430516442170873/62500000000000000:ℚ) (731301842785,734074908042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494)⟩,⟨powerIntervalFromScaled (25697072291110377/62500000000000000:ℚ) (2729764093723,2734897620625), powerIntervalFromScaled (477597111423007151/1000000000000000000:ℚ) (3397534327704,3402845912679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45360474509207151/1000000000000000000:ℚ) (109052343604,109767721180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811)⟩,⟨powerIntervalFromScaled (78359945990518643/1000000000000000000:ℚ) (242359521054,243667639656), powerIntervalFromScaled (78905251199197303/500000000000000000:ℚ) (673927652783,676563142416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343)⟩,⟨powerIntervalFromScaled (213420872324202697/500000000000000000:ℚ) (2883254396997,2888447914745), powerIntervalFromScaled (496304363563181357/1000000000000000000:ℚ) (3593683633633,3599009548617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087), powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49410808229381357/1000000000000000000:ℚ) (123565318460,124353415558)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530)⟩,⟨powerIntervalFromScaled (1587278681069933/100000000000000000:ℚ) (23521288119,23728196772), powerIntervalFromScaled (178286981984755381/1000000000000000000:ℚ) (805403427791,808344577616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176)⟩,⟨powerIntervalFromScaled (419621212750644619/1000000000000000000:ℚ) (2812282972536,2817450261051), powerIntervalFromScaled (56530793779430067/100000000000000000:ℚ) (4346410531550,4351654308530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10350967203690067/100000000000000000:ℚ) (363961205673,365710410732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37350734873403077/250000000000000000:ℚ) (622127622321,624632826194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365)⟩,⟨powerIntervalFromScaled (115451583768046923/250000000000000000:ℚ) (3234693276090,3239980548802), powerIntervalFromScaled (38715417921015047/62500000000000000:ℚ) (4967675430010,4972707279638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7943332556027547/62500000000000000:ℚ) (491220020117,493366719738)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111225221488358421/1000000000000000000:ℚ) (404264512995,406145688914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796)⟩,⟨powerIntervalFromScaled (513329575837541579/1000000000000000000:ℚ) (3775186010288,3780511359278), powerIntervalFromScaled (136600591869604007/200000000000000000:ℚ) (5729538333075,5734157835574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31819295602024007/200000000000000000:ℚ) (681965192299,684620368394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135618088667066567/1000000000000000000:ℚ) (540087328147,542373146137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892)⟩,⟨powerIntervalFromScaled (114870744384818153/200000000000000000:ℚ) (4448383518634,4453600866650), powerIntervalFromScaled (756118448157266567/1000000000000000000:ℚ) (6647226069744,6651155443075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199656388170866567/1000000000000000000:ℚ) (950239494474,953481357101)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41047329773309283/200000000000000000:ℚ) (989285618882,992602850276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650)⟩,⟨powerIntervalFromScaled (5039301094002879/7812500000000000:ℚ) (5270226171262,5275113166570), powerIntervalFromScaled (167785171708109283/200000000000000000:ℚ) (7737009988695,7739883041033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078)⟩,⟨powerIntervalFromScaled (63073182381127/3906250000000000:ℚ) (24116667419,24327933402), powerIntervalFromScaled (49780280227529283/200000000000000000:ℚ) (1311290537496,1315151132035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (142315938517512769/500000000000000000:ℚ) (1595149145994,1599391869546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (465775030366262769/500000000000000000:ℚ) (9016033289044,9017384772778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (153476059803612769/500000000000000000:ℚ) (1781138364634,1785590792928)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T32Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T32Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T32Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T32Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T32Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T32Pack4Fast.wy smallRowParametersB7T32Pack4Fast.wz smallRowParametersB7T32Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T33Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9363578273129/8000000000000:ℚ),(4681074273129/8000000000000:ℚ),(-339291/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1806766420337,1821003232657)⟩,⟨powerIntervalFromScaled (90338321016737231/500000000000000000:ℚ) (821221934181,824197651972), powerIntervalFromScaled (968227979660758421/1000000000000000000:ℚ) (9539282412470,9539933518107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (273875517/1070728000:ℚ) (511876781117,518903607234)⟩,⟨powerIntervalFromScaled (25593839055737231/500000000000000000:ℚ) (130110033843,130930094356), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445)⟩,⟨powerIntervalFromScaled (78435435335037231/500000000000000000:ℚ) (668073855145,670694919563), powerIntervalFromScaled (968227979660758421/1000000000000000000:ℚ) (9539282412470,9539933518107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1806766420337,1821003232657), powerIntervalFromScaled (723704047/3212184000:ℚ) (388166524431,393994784729)⟩,⟨powerIntervalFromScaled (35153559714403703/62500000000000000:ℚ) (4314426419256,4319677776490), powerIntervalFromScaled (42437459511765299/40000000000000000:ℚ) (10901179929311,10902543111322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (511876781117,518903607234), powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011)⟩,⟨powerIntervalFromScaled (32833290124666203/62500000000000000:ℚ) (3904831581349,3910148757402), powerIntervalFromScaled (37229061010073299/40000000000000000:ℚ) (9004391957361,9005758533359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445), powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771)⟩,⟨powerIntervalFromScaled (34007821700303703/62500000000000000:ℚ) (4110560158727,4115851661055), powerIntervalFromScaled (41481825442917299/40000000000000000:ℚ) (10544951749679,10545762634641)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (388166524431,393994784729), powerIntervalFromScaled (11935197/2141456000:ℚ) (122051338,128552744)⟩,⟨powerIntervalFromScaled (438546196972120029/500000000000000000:ℚ) (8256556554564,8258845776231), powerIntervalFromScaled (556086735960385033/500000000000000000:ℚ) (11677573040018,11680197769484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011), powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092)⟩,⟨powerIntervalFromScaled (430555474654720029/500000000000000000:ℚ) (8037711885799,8040252968291), powerIntervalFromScaled (537258302774485033/500000000000000000:ℚ) (11105320112351,11107007445646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771), powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805)⟩,⟨powerIntervalFromScaled (435767906269070029/500000000000000000:ℚ) (8180256353174,8182634349622), powerIntervalFromScaled (546813733062485033/500000000000000000:ℚ) (11394608626275,11396764621995)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (122051338,128552744), powerIntervalFromScaled (1626436049/25697472000:ℚ) (24374491621,25056597721)⟩,⟨powerIntervalFromScaled (267375433697948149/250000000000000000:ℚ) (11029796492756,11031363263012), powerIntervalFromScaled (1098346414463892897/1000000000000000000:ℚ) (11466400471222,11468674435198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092), powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869)⟩,⟨powerIntervalFromScaled (260455677969248149/250000000000000000:ℚ) (10615883014839,10616802497636), powerIntervalFromScaled (1082666248232392897/1000000000000000000:ℚ) (11228398256616,11230283662324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805), powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340)⟩,⟨powerIntervalFromScaled (263545217907473149/250000000000000000:ℚ) (10800072224813,10801276907580), powerIntervalFromScaled (1092920818672692897/1000000000000000000:ℚ) (11383870239225,11386008645990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1626436049/25697472000:ℚ) (24374491621,25056597721), powerIntervalFromScaled (1554824867/12848736000:ℚ) (100126707879,102263752843)⟩,⟨powerIntervalFromScaled (1087637111274358733/1000000000000000000:ℚ) (11303678731703,11305686254510), powerIntervalFromScaled (1113133919956015971/1000000000000000000:ℚ) (11692286355845,11694935732408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869), powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502)⟩,⟨powerIntervalFromScaled (1048558288808458733/1000000000000000000:ℚ) (10716148277230,10717222441383), powerIntervalFromScaled (1085869688548715971/1000000000000000000:ℚ) (11276894147674,11278858137907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (174987506025,178265229340), powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515)⟩,⟨powerIntervalFromScaled (1060001679607158733/1000000000000000000:ℚ) (10887171499260,10888512639754), powerIntervalFromScaled (1098072618515615971/1000000000000000000:ℚ) (11462231195851,11464498290996)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349)⟩ ![
    ⟨⟨powerIntervalFromScaled (1554824867/12848736000:ℚ) (100126707879,102263752843), powerIntervalFromScaled (453089009/3023232000:ℚ) (159607124026,162665387304)⟩,⟨powerIntervalFromScaled (1099050192191870289/1000000000000000000:ℚ) (11477119556541,11479411190184), powerIntervalFromScaled (69450287804410283/62500000000000000:ℚ) (11662736655620,11665336559078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502), powerIntervalFromScaled (2356559423/8565824000:ℚ) (599970865952,607764136787)⟩,⟨powerIntervalFromScaled (1054540317243570289/1000000000000000000:ℚ) (10805444389320,10806657459196), powerIntervalFromScaled (67036950366829033/62500000000000000:ℚ) (11076304556766,11077945482265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (372948847325,378618069515), powerIntervalFromScaled (543162403/2141456000:ℚ) (502574893459,509516888568)⟩,⟨powerIntervalFromScaled (1064365042065470289/1000000000000000000:ℚ) (10952606476808,10954050799513), powerIntervalFromScaled (67745149432872783/62500000000000000:ℚ) (11247406778307,11249322949967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (453089009/3023232000:ℚ) (159607124026,162665387304), powerIntervalFromScaled (1530954473/8565824000:ℚ) (234304711476,238374113168)⟩,⟨powerIntervalFromScaled (1097224819138837619/1000000000000000000:ℚ) (11449324208103,11451570053097), powerIntervalFromScaled (554527499824991827/500000000000000000:ℚ) (11629840664944,11632385620674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (599970865952,607764136787), powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158)⟩,⟨powerIntervalFromScaled (1047511735139837619/1000000000000000000:ℚ) (10700549921529,10701599932007), powerIntervalFromScaled (532509312728691827/500000000000000000:ℚ) (10962418524957,10963878368954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (502574893459,509516888568), powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170)⟩,⟨powerIntervalFromScaled (1054905349438637619/1000000000000000000:ℚ) (10810900908888,10812122501536), powerIntervalFromScaled (537379111353341827/500000000000000000:ℚ) (11108962941009,11110656108464)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/8565824000:ℚ) (234304711476,238374113168), powerIntervalFromScaled (379754819/1606092000:ℚ) (431258499059,437522445985)⟩,⟨powerIntervalFromScaled (216237656597177817/200000000000000000:ℚ) (11206045966479,11207895253993), powerIntervalFromScaled (552129764426312769/500000000000000000:ℚ) (11556559678630,11558982715801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (527509386420962769/500000000000000000:ℚ) (10812596544005,10813820785953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (653340956425,661568810170), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (531177952178862769/500000000000000000:ℚ) (10922461213451,10923857930412)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (431258499059,437522445985), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1026002363260,1036774669131)⟩,⟨powerIntervalFromScaled (10240125330869/10000000000000:ℚ) (10352195407372,10352714688190), powerIntervalFromScaled (1096937419171829711/1000000000000000000:ℚ) (11444949838470,11447188486263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015)⟩,⟨powerIntervalFromScaled (1898237611197/2000000000000:ℚ) (9265507931519,9266530811405), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963)⟩,⟨powerIntervalFromScaled (9236689617037/10000000000000:ℚ) (8904822503901,8906317274007), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1026002363260,1036774669131), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1904401316897,1918944142747)⟩,⟨powerIntervalFromScaled (947914216607184029/1000000000000000000:ℚ) (9248334383781,9249380198519), powerIntervalFromScaled (270193092277526851/250000000000000000:ℚ) (11199758339294,11201597478533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412)⟩,⟨powerIntervalFromScaled (863079520640684029/1000000000000000000:ℚ) (8064568583889,8067079216876), powerIntervalFromScaled (251553369787501851/250000000000000000:ℚ) (10090766012643,10090898142159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963), powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699)⟩,⟨powerIntervalFromScaled (797145721611984029/1000000000000000000:ℚ) (7180644013134,7184086218857), powerIntervalFromScaled (245210141957851851/250000000000000000:ℚ) (9721353242424,9721750796336)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1904401316897,1918944142747), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3081494001402,3098178659611)⟩,⟨powerIntervalFromScaled (436394070295514967/500000000000000000:ℚ) (8197433184165,8199791284862), powerIntervalFromScaled (33483629886658741/31250000000000000:ℚ) (11059511805882,11061125923255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728)⟩,⟨powerIntervalFromScaled (392125800439664967/500000000000000000:ℚ) (7011603606988,7015206607622), powerIntervalFromScaled (3854768246566327/3906250000000000:ℚ) (9808058519224,9808333589654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699), powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822)⟩,⟨powerIntervalFromScaled (331009831584964967/500000000000000000:ℚ) (5474228375953,5479003425559), powerIntervalFromScaled (7194847126223279/7812500000000000:ℚ) (8866421617692,8867965399384)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3081494001402,3098178659611), powerIntervalFromScaled (968151347/1511616000:ℚ) (3785941221654,3802846969777)⟩,⟨powerIntervalFromScaled (440160747893985329/500000000000000000:ℚ) (8300999506392,8303236548678), powerIntervalFromScaled (1007088460161863723/1000000000000000000:ℚ) (10103568367332,10103719229032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4665495290683,4681840056618)⟩,⟨powerIntervalFromScaled (396211093551935329/500000000000000000:ℚ) (7118571646928,7122073572889), powerIntervalFromScaled (918569510721463723/1000000000000000000:ℚ) (8833096191359,8834682311984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822), powerIntervalFromScaled (862020773/1070728000:ℚ) (6233444348211,6246974033810)⟩,⟨powerIntervalFromScaled (317954394692335329/500000000000000000:ℚ) (5161707205982,5166649124545), powerIntervalFromScaled (796215239777363723/1000000000000000000:ℚ) (7168403031158,7171857075628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3785941221654,3802846969777), powerIntervalFromScaled (747574441/1070728000:ℚ) (4569473059688,4585918880923)⟩,⟨powerIntervalFromScaled (26721935784303889/31250000000000000:ℚ) (7955907681428,7958540710563), powerIntervalFromScaled (499840314307979971/500000000000000000:ℚ) (9995334871970,9995341621085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4665495290683,4681840056618), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743)⟩,⟨powerIntervalFromScaled (24048894175491389/31250000000000000:ℚ) (6820613996610,6824391573604), powerIntervalFromScaled (455862610856529971/500000000000000000:ℚ) (8737116013686,8738823056479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6233444348211,6246974033810), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (2244481282629783/3906250000000000:ℚ) (4451025468850,4456242086855), powerIntervalFromScaled (377465157980129971/500000000000000000:ℚ) (6631972988169,6635915404682)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4569473059688,4585918880923), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5433328679294,5448554148827)⟩,⟨powerIntervalFromScaled (33267536823554701/40000000000000000:ℚ) (7639697525600,7642674422215), powerIntervalFromScaled (248575819838119781/250000000000000000:ℚ) (9916889971179,9917009735319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759)⟩,⟨powerIntervalFromScaled (30011251695826701/40000000000000000:ℚ) (6572395828140,6576388703101), powerIntervalFromScaled (227161304587869781/250000000000000000:ℚ) (8694031969348,8695792797727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8633686649702,8639506982385)⟩,⟨powerIntervalFromScaled (20503725489322701/40000000000000000:ℚ) (3767276774527,3772602415825), powerIntervalFromScaled (178293232094919781/250000000000000000:ℚ) (6102990670423,6107353202524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5433328679294,5448554148827), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6378665736561,6391835344810)⟩,⟨powerIntervalFromScaled (50638171539135377/62500000000000000:ℚ) (7353214927546,7356487046168), powerIntervalFromScaled (991033903338081357/1000000000000000000:ℚ) (9869291646179,9869479548259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332)⟩,⟨powerIntervalFromScaled (45921358373372877/62500000000000000:ℚ) (6374492795130,6378647637765), powerIntervalFromScaled (909453380474281357/1000000000000000000:ℚ) (8705330289741,8707077043224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8633686649702,8639506982385), powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748)⟩,⟨powerIntervalFromScaled (28127262070772877/62500000000000000:ℚ) (3114968340110,3120230200521), powerIntervalFromScaled (670998106297281357/1000000000000000000:ℚ) (5583022222117,5587733049300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6378665736561,6391835344810), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7406571411832,7416778356070)⟩,⟨powerIntervalFromScaled (790782024861244619/1000000000000000000:ℚ) (7097057936236,7100580378430), powerIntervalFromScaled (98994028393880067/100000000000000000:ℚ) (9853385947803,9853596545340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626)⟩,⟨powerIntervalFromScaled (723095551805644619/1000000000000000000:ℚ) (6227430811542,6231700273547), powerIntervalFromScaled (91425987953500067/100000000000000000:ℚ) (8772621949791,8774284436562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973)⟩,⟨powerIntervalFromScaled (386292776970944619/1000000000000000000:ℚ) (2492043208588,2497058884498), powerIntervalFromScaled (62845172879550067/100000000000000000:ℚ) (5073523529456,5078507652068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7406571411832,7416778356070), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8518071285499,8524340827177)⟩,⟨powerIntervalFromScaled (193375594022746923/250000000000000000:ℚ) (6871657290239,6875388958738), powerIntervalFromScaled (61942659739340047/62500000000000000:ℚ) (9869999440373,9870186331658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642)⟩,⟨powerIntervalFromScaled (178869164936121923/250000000000000000:ℚ) (6131811213334,6136152514007), powerIntervalFromScaled (57697742337840047/62500000000000000:ℚ) (8897710080784,8899213946664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973), powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737)⟩,⟨powerIntervalFromScaled (80502162083746923/250000000000000000:ℚ) (1910197982049,1914779191212), powerIntervalFromScaled (36643103453746297/62500000000000000:ℚ) (4584072825700,4589249775193)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8518071285499,8524340827177), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9714136592057,9715429054243)⟩,⟨powerIntervalFromScaled (758461546092841579/1000000000000000000:ℚ) (6677338818242,6681242293167), powerIntervalFromScaled (198902937683384007/200000000000000000:ℚ) (9919970328027,9920085671184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461)⟩,⟨powerIntervalFromScaled (711922589471041579/1000000000000000000:ℚ) (6087366405261,6091740365191), powerIntervalFromScaled (187251101930704007/200000000000000000:ℚ) (9082639482056,9083904198137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286)⟩,⟨powerIntervalFromScaled (257249881188541579/1000000000000000000:ℚ) (1376034937181,1379989903424), powerIntervalFromScaled (108796074015184007/200000000000000000:ℚ) (4108962532903,4114254292991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9714136592057,9715429054243), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10990903692597,10995690229782)⟩,⟨powerIntervalFromScaled (149052435907018153/200000000000000000:ℚ) (6508266699258,6512313015115), powerIntervalFromScaled (1000285586866066567/1000000000000000000:ℚ) (10004166173014,10004172211683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782)⟩,⟨powerIntervalFromScaled (142429597767018153/200000000000000000:ℚ) (6090182067547,6094553972337), powerIntervalFromScaled (953701070322066567/1000000000000000000:ℚ) (9330927969208,9331863061599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286), powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171)⟩,⟨powerIntervalFromScaled (38414396639238153/200000000000000000:ℚ) (897972648145,901109963206), powerIntervalFromScaled (501557740686566567/1000000000000000000:ℚ) (3649387556506,3654714678393)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10990903692597,10995690229782), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12351584538730,12363611798821)⟩,⟨powerIntervalFromScaled (22944118781727141/31250000000000000:ℚ) (6367777591361,6371937775549), powerIntervalFromScaled (201783716702129283/200000000000000000:ℚ) (10130362460889,10130552603404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782), powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008)⟩,⟨powerIntervalFromScaled (11197567792133883/15625000000000000:ℚ) (6146435662591,6150766114798), powerIntervalFromScaled (195194578955789283/200000000000000000:ℚ) (9650956608749,9651452786368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171), powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547)⟩,⟨powerIntervalFromScaled (3953882741958391/31250000000000000:ℚ) (488010262039,490147584305), powerIntervalFromScaled (91810924906669283/200000000000000000:ℚ) (3206575680387,3211857570194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12351584538730,12363611798821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (510110773063612769/500000000000000000:ℚ) (10296337978453,10296773726666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (501376123144712769/500000000000000000:ℚ) (10040172776341,10040231109646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (208250285169462769/500000000000000000:ℚ) (2781783010784,2786938234514)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T33Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T33Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (281975899/377904000:ℚ) (5281660630606,5297148980238)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264857449012012769/500000000000000000:ℚ) (3952507371820,3957819964868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2671034601804,2687258372085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (287403786161662769/500000000000000000:ℚ) (4453519389411,4458735316226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5281660630606,5297148980238), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6236651363509,6250173263148)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14026804058713299/40000000000000000:ℚ) (2163588456262,2168386489623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2671034601804,2687258372085), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (9517176254166203/62500000000000000:ℚ) (639674464667,642224477631), powerIntervalFromScaled (24469308173921299/40000000000000000:ℚ) (4877564659952,4882634572454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231), powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12219738468793299/40000000000000000:ℚ) (1768787316981,1773226725665)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6236651363509,6250173263148), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6746491594439,6758682255828)⟩,⟨powerIntervalFromScaled (100618511817920029/500000000000000000:ℚ) (961249093158,964512438493), powerIntervalFromScaled (185554335441714671/500000000000000000:ℚ) (2350252441901,2355182375991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556)⟩,⟨powerIntervalFromScaled (223832896281520029/500000000000000000:ℚ) (3091029694558,3096285682886), powerIntervalFromScaled (312549841041564671/500000000000000000:ℚ) (5034040291721,5039042594480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273)⟩,⟨powerIntervalFromScaled (34585456795670029/500000000000000000:ℚ) (201988224518,203131994928), powerIntervalFromScaled (135185588738014671/500000000000000000:ℚ) (1479758992936,1483856027192)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6746491594439,6758682255828), powerIntervalFromScaled (4366528973/5139494400:ℚ) (7009560180868,7020994119052)⟩,⟨powerIntervalFromScaled (4552567188000317/15625000000000000:ℚ) (1650565666267,1654874002181), powerIntervalFromScaled (363717948395379289/1000000000000000000:ℚ) (2282191939536,2287076361369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542)⟩,⟨powerIntervalFromScaled (2083107734308673/3906250000000000:ℚ) (3991379160802,3996687400910), powerIntervalFromScaled (610597181885779289/1000000000000000000:ℚ) (4864344072832,4869419368218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646)⟩,⟨powerIntervalFromScaled (278320618305899/1953125000000000:ℚ) (580588586904,582984812946), powerIntervalFromScaled (231226445648279289/1000000000000000000:ℚ) (1177517115520,1181167768470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4366528973/5139494400:ℚ) (7009560180868,7020994119052), powerIntervalFromScaled (44045044549/51394944000:ℚ) (7143139159611,7154171459262)⟩,⟨powerIntervalFromScaled (321904936138278597/1000000000000000000:ℚ) (1909299296052,1913879653163), powerIntervalFromScaled (355741649141464339/1000000000000000000:ℚ) (2209450884875,2214283412515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146)⟩,⟨powerIntervalFromScaled (561328945349878597/1000000000000000000:ℚ) (4301792285257,4307046542417), powerIntervalFromScaled (598152499394264339/1000000000000000000:ℚ) (4720198611902,4725329194061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8503309169821,8509635553646), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8723836659455,8729301812086)⟩,⟨powerIntervalFromScaled (164391900855878597/1000000000000000000:ℚ) (715377023514,718112580629), powerIntervalFromScaled (206366750246164339/1000000000000000000:ℚ) (997253334570,1000585668220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (44045044549/51394944000:ℚ) (7143139159611,7154171459262), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (326921479620924383/1000000000000000000:ℚ) (1952921019134,1957542032901), powerIntervalFromScaled (179230038743385033/500000000000000000:ℚ) (2234158453768,2239008991332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (299203217912185033/500000000000000000:ℚ) (4723126236357,4728255758331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8723836659455,8729301812086), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995)⟩,⟨powerIntervalFromScaled (160592428856124383/1000000000000000000:ℚ) (691352840659,694030836192), powerIntervalFromScaled (100195163751185033/500000000000000000:ℚ) (955346625609,958598476501)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (17845870711/20557977600:ℚ) (7346069473557,7356469821795)⟩,⟨powerIntervalFromScaled (84090103096098149/250000000000000000:ℚ) (2035835144334,2040529571098), powerIntervalFromScaled (352173027166628573/1000000000000000000:ℚ) (2177147881848,2181956258851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (37350239243/51394944000:ℚ) (4986468959711,5002411223166)⟩,⟨powerIntervalFromScaled (142941568061823149/250000000000000000:ℚ) (4419139111581,4424364388341), powerIntervalFromScaled (589500555643828573/1000000000000000000:ℚ) (4620793681201,4625958691603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9060366357989,9064468371220)⟩,⟨powerIntervalFromScaled (41390139360473149/250000000000000000:ℚ) (722818359287,725571506484), powerIntervalFromScaled (185239078000428573/1000000000000000000:ℚ) (851691280209,854732344174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (17845870711/20557977600:ℚ) (7346069473557,7356469821795), powerIntervalFromScaled (2635562011/3023232000:ℚ) (7414397125741,7424578888403)⟩,⟨powerIntervalFromScaled (336826331691359573/1000000000000000000:ℚ) (2039955991635,2044653937781), powerIntervalFromScaled (352036517424811463/1000000000000000000:ℚ) (2175915185187,2180722626907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (4986468959711,5002411223166), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537)⟩,⟨powerIntervalFromScaled (570815933577959573/1000000000000000000:ℚ) (4408413287643,4413641402314), powerIntervalFromScaled (587996568809411463/1000000000000000000:ℚ) (4603582113583,4608752772766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9060366357989,9064468371220), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119)⟩,⟨powerIntervalFromScaled (161513742119759573/1000000000000000000:ℚ) (697154532453,699846538093), powerIntervalFromScaled (180606828981611463/1000000000000000000:ℚ) (820758427486,823733138708)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (13/64:ℚ) (309687848395,314663617343)⟩ ![
    ⟨⟨powerIntervalFromScaled (2635562011/3023232000:ℚ) (7414397125741,7424578888403), powerIntervalFromScaled (29996287731/34263296000:ℚ) (7483067322051,7493026502506)⟩,⟨powerIntervalFromScaled (168356106999866077/500000000000000000:ℚ) (2038946428780,2043643513832), powerIntervalFromScaled (70265419690048849/200000000000000000:ℚ) (2169512608332,2174315175953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5151981255307,5167678575822)⟩,⟨powerIntervalFromScaled (284623503334066077/500000000000000000:ℚ) (4390723884115,4395956596649), powerIntervalFromScaled (117176173361168849/200000000000000000:ℚ) (4579404430216,4584582867134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9174076377263,9177704784119), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9288554443767,9291699541901)⟩,⟨powerIntervalFromScaled (78422455030116077/500000000000000000:ℚ) (667912352356,670533017739), powerIntervalFromScaled (35071834659608849/200000000000000000:ℚ) (786155466161,789053945090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (309687848395,314663617343), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (29996287731/34263296000:ℚ) (7483067322051,7493026502506), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7552080323335,7561812907582)⟩,⟨powerIntervalFromScaled (336024407777647233/1000000000000000000:ℚ) (2032864966178,2037556848791), powerIntervalFromScaled (350051887392592897/1000000000000000000:ℚ) (2158018679009,2162812427920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5151981255307,5167678575822), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017)⟩,⟨powerIntervalFromScaled (567065772434147233/1000000000000000000:ℚ) (4366168126838,4371407050962), powerIntervalFromScaled (583160494066992897/1000000000000000000:ℚ) (4548375817948,4553563965785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9288554443767,9291699541901), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297)⟩,⟨powerIntervalFromScaled (151560360706147233/1000000000000000000:ℚ) (635294830672,637833725586), powerIntervalFromScaled (169503175220992897/1000000000000000000:ℚ) (748101028620,750913116446)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036)⟩ ![
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7552080323335,7561812907582), powerIntervalFromScaled (90748372831/102789888000:ℚ) (7621436389540,7630938346257)⟩,⟨powerIntervalFromScaled (334769651932958733/1000000000000000000:ℚ) (2021785409459,2026467746185), powerIntervalFromScaled (13928738725054407/40000000000000000:ℚ) (2141527216503,2146308157376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5320422798972,5335845838467)⟩,⟨powerIntervalFromScaled (564278902711958733/1000000000000000000:ℚ) (4334857575586,4340104130039), powerIntervalFromScaled (23193718490638407/40000000000000000:ℚ) (4510626193292,4515825742410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9519817862213,9521967023587)⟩,⟨powerIntervalFromScaled (145666784199958733/1000000000000000000:ℚ) (599532031105,601978472325), powerIntervalFromScaled (6521854640994407/40000000000000000:ℚ) (706839576697,709554814333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (90748372831/102789888000:ℚ) (7621436389540,7630938346257), powerIntervalFromScaled (607520851/685265920:ℚ) (7691135779718,7700403060311)⟩,⟨powerIntervalFromScaled (83238783206879079/250000000000000000:ℚ) (2005796943599,2010465349898), powerIntervalFromScaled (21614685306826901/62500000000000000:ℚ) (2120147559572,2124911622029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5320422798972,5335845838467), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937)⟩,⟨powerIntervalFromScaled (140223379316229079/250000000000000000:ℚ) (4296918455857,4302173817372), powerIntervalFromScaled (35996020247876901/62500000000000000:ℚ) (4466300693875,4471513046668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9519817862213,9521967023587), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9636604776941,9638241204643)⟩,⟨powerIntervalFromScaled (34792829598579079/250000000000000000:ℚ) (560882904246,563225942330), powerIntervalFromScaled (9749801102620651/62500000000000000:ℚ) (662643090241,665250705381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (9/64:ℚ) (138923695454,141675809230)⟩ ![
    ⟨⟨powerIntervalFromScaled (607520851/685265920:ℚ) (7691135779718,7700403060311), powerIntervalFromScaled (91507882469/102789888000:ℚ) (7761178752036,7770207290687)⟩,⟨powerIntervalFromScaled (165294277656928237/500000000000000000:ℚ) (1985004345685,1989654359482), powerIntervalFromScaled (171455067907773937/500000000000000000:ℚ) (2094004958916,2098747958161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5491801382410,5506920295693)⟩,⟨powerIntervalFromScaled (278458627406628237/500000000000000000:ℚ) (4252492132081,4257757190250), powerIntervalFromScaled (285724633023573937/500000000000000000:ℚ) (4415560365095,4420786592935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9636604776941,9638241204643), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9754162864542,9755276644961)⟩,⟨powerIntervalFromScaled (66040809943228237/500000000000000000:ℚ) (519637672985,521866089601), powerIntervalFromScaled (74181618046623937/500000000000000000:ℚ) (615813230556,618302134832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (138923695454,141675809230), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (91507882469/102789888000:ℚ) (7761178752036,7770207290687), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7831565563778,7840351277497)⟩,⟨powerIntervalFromScaled (32767823291924213/100000000000000000:ℚ) (1959528357570,1964155405702), powerIntervalFromScaled (339453493914515971/1000000000000000000:ℚ) (2063241187589,2067958794477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5491801382410,5506920295693), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570)⟩,⟨powerIntervalFromScaled (55235836321194213/100000000000000000:ℚ) (4201735767869,4207011082082), powerIntervalFromScaled (566391230877115971/1000000000000000000:ℚ) (4358583116376,4363823918857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9754162864542,9755276644961), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692)⟩,⟨powerIntervalFromScaled (12440595419974213/100000000000000000:ℚ) (476120937755,478223256650), powerIntervalFromScaled (140155082663915971/1000000000000000000:ℚ) (566684118656,569042917682)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349)⟩ ![
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7831565563778,7840351277497), powerIntervalFromScaled (46323573463/51394944000:ℚ) (7973371730311,7981659476735)⟩,⟨powerIntervalFromScaled (317150783248770289/1000000000000000000:ℚ) (1868247261424,1872788038899), powerIntervalFromScaled (21128794955041533/62500000000000000:ℚ) (2050886293768,2055593516532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5754393023104,5768998690313)⟩,⟨powerIntervalFromScaled (538416861890970289/1000000000000000000:ℚ) (4047717527499,4053018487895), powerIntervalFromScaled (35209864269647783/62500000000000000:ℚ) (4324524922719,4329773923537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10110957706504,10111471871759)⟩,⟨powerIntervalFromScaled (104169543746370289/1000000000000000000:ℚ) (367355659724,369116220129), powerIntervalFromScaled (8372999119391533/62500000000000000:ℚ) (530514617298,532773707594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (46323573463/51394944000:ℚ) (7973371730311,7981659476735), powerIntervalFromScaled (7783888047/8565824000:ℚ) (8116556320231,8124329562512)⟩,⟨powerIntervalFromScaled (308629274204437619/1000000000000000000:ℚ) (1795372973172,1799840252759), powerIntervalFromScaled (163839269510741827/500000000000000000:ℚ) (1959531031624,1964158082191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5754393023104,5768998690313), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950)⟩,⟨powerIntervalFromScaled (526324987260637619/1000000000000000000:ℚ) (3915611591560,3920927804670), powerIntervalFromScaled (274788204871091827/500000000000000000:ℚ) (4170857534031,4176138654329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10110957706504,10111471871759), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10351897825753,10353547810021)⟩,⟨powerIntervalFromScaled (85707449453537619/1000000000000000000:ℚ) (276262578050,277701067282), powerIntervalFromScaled (56959970701091827/500000000000000000:ℚ) (418651927676,420578769435)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7783888047/8565824000:ℚ) (8116556320231,8124329562512), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (56712846572157817/200000000000000000:ℚ) (1586416053600,1590648185325), powerIntervalFromScaled (158017183988562769/500000000000000000:ℚ) (1858647924306,1863179259301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (267187615499912769/500000000000000000:ℚ) (4003408227107,4008715008948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10351897825753,10353547810021), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (8047810548277817/200000000000000000:ℚ) (91543661239,92167521394), powerIntervalFromScaled (46250108712462769/500000000000000000:ℚ) (308823857037,310381844910)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9004723344240,9009054742115)⟩,⟨powerIntervalFromScaled (453569051577/2000000000000:ℚ) (1144619330395,1148215070447), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250)⟩,⟨powerIntervalFromScaled (16789895411/40000000000:ℚ) (2813518339517,2818686106576), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9288673917/156250000000:ℚ) (161889373086,162858224629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9004723344240,9009054742115), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (177174213722384029/1000000000000000000:ℚ) (798070584930,800995558082), powerIntervalFromScaled (70725067753026851/250000000000000000:ℚ) (1580992626214,1585218145165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (350460128721484029/1000000000000000000:ℚ) (2161696206563,2166492786677), powerIntervalFromScaled (119138976242101851/250000000000000000:ℚ) (3386719484077,3392029810681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (707778111548149/250000000000000000:ℚ) (1895587383,1919243638), powerIntervalFromScaled (154786055800715971/1000000000000000000:ℚ) (655143392980,657732328876)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (50880631291/51394944000:ℚ) (9783133157466,9784117143167)⟩,⟨powerIntervalFromScaled (102097146117714967/500000000000000000:ℚ) (981954442726,985257696212), powerIntervalFromScaled (237123116334175617/1000000000000000000:ℚ) (1221640523208,1225362741483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8096632879235,8104478408402)⟩,⟨powerIntervalFromScaled (186079082855964967/500000000000000000:ℚ) (2359968184450,2364904380748), powerIntervalFromScaled (411100096568875617/1000000000000000000:ℚ) (2729249486266,2734382791404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13205546137983,13222477840533)⟩,⟨powerIntervalFromScaled (93473670980724383/1000000000000000000:ℚ) (313583043203,315158066213), powerIntervalFromScaled (69820888750585033/500000000000000000:ℚ) (563654831352,566005411111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (50880631291/51394944000:ℚ) (9783133157466,9784117143167), powerIntervalFromScaled (100510561/100774400:ℚ) (9943013235211,9943273899553)⟩,⟨powerIntervalFromScaled (204354942816435661/1000000000000000000:ℚ) (983083220061,986388630872), powerIntervalFromScaled (239744602188921403/1000000000000000000:ℚ) (1241420204133,1245173748866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8096632879235,8104478408402), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473)⟩,⟨powerIntervalFromScaled (366834756624435661/1000000000000000000:ℚ) (2310817394432,2315721311335), powerIntervalFromScaled (408394630012021403/1000000000000000000:ℚ) (2703050920048,2708172749029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13205546137983,13222477840533), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830)⟩,⟨powerIntervalFromScaled (102496695862778597/1000000000000000000:ℚ) (358769730406,360501479554), powerIntervalFromScaled (151535181111264339/1000000000000000000:ℚ) (635140653054,637679155779)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9943013235211,9943273899553), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103816191121,10104297093010)⟩,⟨powerIntervalFromScaled (206583182859720711/1000000000000000000:ℚ) (998781579348,1002116799109), powerIntervalFromScaled (122259989314679357/500000000000000000:ℚ) (1277707843319,1281517676814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8529256827111,8535483220531)⟩,⟨powerIntervalFromScaled (363464570107620711/1000000000000000000:ℚ) (2279869808972,2284752626629), powerIntervalFromScaled (203839589335329357/500000000000000000:ℚ) (2696136138905,2701254877729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115)⟩,⟨powerIntervalFromScaled (54768874380470643/500000000000000000:ℚ) (395336113867,397188578792), powerIntervalFromScaled (161491531750779289/1000000000000000000:ℚ) (697014489546,699706157833)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103816191121,10104297093010), powerIntervalFromScaled (34553345559/34263296000:ℚ) (10184607456654,10185466023085)⟩,⟨powerIntervalFromScaled (54773577052932071/250000000000000000:ℚ) (1088364724421,1091863366268), powerIntervalFromScaled (14980843309899221/62500000000000000:ℚ) (1241033616900,1244786553767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8529256827111,8535483220531), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8639319375939,8645117641875)⟩,⟨powerIntervalFromScaled (93282286583182071/250000000000000000:ℚ) (2368968330725,2373910276318), powerIntervalFromScaled (24821839334961721/62500000000000000:ℚ) (2595016309255,2600086890644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13906520249472,13927669914980)⟩,⟨powerIntervalFromScaled (7900062168044529/62500000000000000:ℚ) (487315949675,489451239474), powerIntervalFromScaled (38781520244442929/250000000000000000:ℚ) (657246855686,659841043112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (34553345559/34263296000:ℚ) (10184607456654,10185466023085), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10265745757520,10266986597155)⟩,⟨powerIntervalFromScaled (111065181891870991/500000000000000000:ℚ) (1110466829728,1114004111837), powerIntervalFromScaled (1901996424979529/7812500000000000:ℚ) (1269590756026,1273388129645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8639319375939,8645117641875), powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746)⟩,⟨powerIntervalFromScaled (186639168512320991/500000000000000000:ℚ) (2370352156269,2375294981454), powerIntervalFromScaled (12437010952152491/31250000000000000:ℚ) (2602989669006,2608064251962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13906520249472,13927669914980), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033)⟩,⟨powerIntervalFromScaled (2011495888819067/15625000000000000:ℚ) (500520905449,502694606555), powerIntervalFromScaled (79140017052029009/500000000000000000:ℚ) (676858811237,679501496220)⟩⟩]))

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10265745757520,10266986597155), powerIntervalFromScaled (20883909263/20557977600:ℚ) (10347231309519,10348859046754)⟩,⟨powerIntervalFromScaled (112860144045135329/500000000000000000:ℚ) (1136781144073,1140363599928), powerIntervalFromScaled (247774520532044257/1000000000000000000:ℚ) (1302626997921,1306474617911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8861738022257,8866651639795)⟩,⟨powerIntervalFromScaled (186970514393085329/500000000000000000:ℚ) (2376502066073,2381448786142), powerIntervalFromScaled (399334479011244257/1000000000000000000:ℚ) (2615899490252,2620980477297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045)⟩,⟨powerIntervalFromScaled (130557190923955743/1000000000000000000:ℚ) (510899793084,513103329315), powerIntervalFromScaled (80462248369414671/500000000000000000:ℚ) (693442174687,696125223716)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (51/128:ℚ) (1345195017527,1357630693461)⟩ ![
    ⟨⟨powerIntervalFromScaled (20883909263/20557977600:ℚ) (10347231309519,10348859046754), powerIntervalFromScaled (209218847449/205579776000:ℚ) (10388104371954,10389927297042)⟩,⟨powerIntervalFromScaled (233984219673170467/1000000000000000000:ℚ) (1198089149610,1201773461912), powerIntervalFromScaled (246065524719003509/1000000000000000000:ℚ) (1289522742694,1293350578845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8861738022257,8866651639795), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8917821092240,8922507592972)⟩,⟨powerIntervalFromScaled (380726190080170467/1000000000000000000:ℚ) (2439757941803,2444743396430), powerIntervalFromScaled (394614853445203509/1000000000000000000:ℚ) (2570858855867,2575917096445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14192389561566,14215306895045), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14264347126396,14287713635819)⟩,⟨powerIntervalFromScaled (138450300485696491/1000000000000000000:ℚ) (556643070601,558974534739), powerIntervalFromScaled (155794414204529533/1000000000000000000:ℚ) (661387489796,663991986274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1345195017527,1357630693461), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (209218847449/205579776000:ℚ) (10388104371954,10389927297042), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10429064327802,10431083602726)⟩,⟨powerIntervalFromScaled (236277936658902263/1000000000000000000:ℚ) (1215284857281,1218996911468), powerIntervalFromScaled (62141805136468497/250000000000000000:ℚ) (1308719443635,1312576196375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8917821092240,8922507592972), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8974095725462,8978552714048)⟩,⟨powerIntervalFromScaled (381531025526702263/1000000000000000000:ℚ) (2447295870372,2452285781258), powerIntervalFromScaled (98898887129318497/250000000000000000:ℚ) (2580197564661,2585260614707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14264347126396,14287713635819), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204)⟩,⟨powerIntervalFromScaled (34764263724581503/250000000000000000:ℚ) (560210319026,562551524192), powerIntervalFromScaled (156645657288897737/1000000000000000000:ℚ) (666673196959,669290798799)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (53/128:ℚ) (1462863021559,1475818679401)⟩ ![
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10429064327802,10431083602726), powerIntervalFromScaled (209978357087/205579776000:ℚ) (10470111203857,10472327992552)⟩,⟨powerIntervalFromScaled (238712872800174689/1000000000000000000:ℚ) (1233623624546,1237364876238), powerIntervalFromScaled (251210163877171369/1000000000000000000:ℚ) (1329096936494,1332983938107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8974095725462,8978552714048), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9030562021447,9034787095840)⟩,⟨powerIntervalFromScaled (382466962471374689/1000000000000000000:ℚ) (2456070888785,2461065944931), powerIntervalFromScaled (396707024111171369/1000000000000000000:ℚ) (2590794540513,2595862988779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14408851084922,14433124697572)⟩,⟨powerIntervalFromScaled (139533497507828631/1000000000000000000:ℚ) (563016467917,565365312616), powerIntervalFromScaled (157366797701825311/1000000000000000000:ℚ) (671161416069,673790098237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1462863021559,1475818679401), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (209978357087/205579776000:ℚ) (10470111203857,10472327992552), powerIntervalFromScaled (105179055953/102789888000:ℚ) (10511245026870,10513660495226)⟩,⟨powerIntervalFromScaled (241289550555586871/1000000000000000000:ℚ) (1253124009708,1256895875005), powerIntervalFromScaled (126997419184714979/500000000000000000:ℚ) (1350674333988,1354592872237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9030562021447,9034787095840), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9087220079484,9091210830946)⟩,⟨powerIntervalFromScaled (383534516983586871/1000000000000000000:ℚ) (2466091994480,2471092871023), powerIntervalFromScaled (198974878305214979/500000000000000000:ℚ) (2602659150117,2607733567901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14408851084922,14433124697572), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139)⟩,⟨powerIntervalFromScaled (69939574868535021/500000000000000000:ℚ) (565055054752,567409436620), powerIntervalFromScaled (157957318435713129/1000000000000000000:ℚ) (674843754024,677481494467)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (55/128:ℚ) (1585889520301,1599342220045)⟩ ![
    ⟨⟨powerIntervalFromScaled (105179055953/102789888000:ℚ) (10511245026870,10513660495226), powerIntervalFromScaled (2809838223/2741063680:ℚ) (10552465823554,10555081139412)⟩,⟨powerIntervalFromScaled (122004242083708071/500000000000000000:ℚ) (1273805295606,1277609147977), powerIntervalFromScaled (51384344025050921/200000000000000000:ℚ) (1373471438156,1377422753169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9087220079484,9091210830946), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9144069998630,9147824011742)⟩,⟨powerIntervalFromScaled (192367098467208071/500000000000000000:ℚ) (2477368705912,2482376061633), powerIntervalFromScaled (79864842972770921/200000000000000000:ℚ) (2615801269314,2620882207983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14481397633646,14506129185139), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14554140665114,14579333087962)⟩,⟨powerIntervalFromScaled (28018708110469079/200000000000000000:ℚ) (566320655690,568678469787), powerIntervalFromScaled (79208355343791929/500000000000000000:ℚ) (677712799658,680357577527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1585889520301,1599342220045), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (2809838223/2741063680:ℚ) (10552465823554,10555081139412), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10593773620580,10596589953729)⟩,⟨powerIntervalFromScaled (246870179941923469/1000000000000000000:ℚ) (1295687479128,1299524646264), powerIntervalFromScaled (259991277946663723/1000000000000000000:ℚ) (1397508729235,1401494010366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9144069998630,9147824011742), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383)⟩,⟨powerIntervalFromScaled (386066502276523469/1000000000000000000:ℚ) (2489911067841,2494925542650), powerIntervalFromScaled (400830860439063723/1000000000000000000:ℚ) (2630231287019,2635319275522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14554140665114,14579333087962), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942)⟩,⟨powerIntervalFromScaled (140176206209336277/1000000000000000000:ℚ) (566808889643,569168026702), powerIntervalFromScaled (158744473579376531/1000000000000000000:ℚ) (679762125048,682411918878)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (57/128:ℚ) (1714310367254,1728235025897)⟩ ![
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10593773620580,10596589953729), powerIntervalFromScaled (12441022139/12092928000:ℚ) (10635168444580,10638186966755)⟩,⟨powerIntervalFromScaled (7808598016078889/31250000000000000:ℚ) (1318791259864,1322663020495), powerIntervalFromScaled (263203973577378793/1000000000000000000:ℚ) (1422807353866,1426827736522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9258345815307,9261619078810)⟩,⟨powerIntervalFromScaled (6055186332953507/15625000000000000:ℚ) (2503729655797,2508751868191), powerIntervalFromScaled (402470147864678793/1000000000000000000:ℚ) (2645960108435,2651055650776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14700216484703,14726339470820)⟩,⟨powerIntervalFromScaled (140126690011521207/1000000000000000000:ℚ) (566516424699,568874769343), powerIntervalFromScaled (1241719639781059/7812500000000000:ℚ) (680986288772,683639074605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1714310367254,1728235025897), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441022139/12092928000:ℚ) (10635168444580,10638186966755), powerIntervalFromScaled (35312855197/34263296000:ℚ) (10676650322147,10679872207027)⟩,⟨powerIntervalFromScaled (126511922551083163/500000000000000000:ℚ) (1343138028002,1347045608675), powerIntervalFromScaled (266560261931107127/1000000000000000000:ℚ) (1449389112669,1453445675104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9258345815307,9261619078810), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9315771909793,9318801148743)⟩,⟨powerIntervalFromScaled (194565475465283163/500000000000000000:ℚ) (2518835579771,2523866124267), powerIntervalFromScaled (404242524858407127/1000000000000000000:ℚ) (2662999157511,2668102730210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14700216484703,14726339470820), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186)⟩,⟨powerIntervalFromScaled (139944542081192873/1000000000000000000:ℚ) (565440986929,567796415856), powerIntervalFromScaled (79501572906866837/500000000000000000:ℚ) (681380841094,684034590581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (59/128:ℚ) (1848160361878,1862529804509)⟩ ![
    ⟨⟨powerIntervalFromScaled (35312855197/34263296000:ℚ) (10676650322147,10679872207027), powerIntervalFromScaled (212256886001/205579776000:ℚ) (10718219279834,10721645703039)⟩,⟨powerIntervalFromScaled (128158394871581063/500000000000000000:ℚ) (1368749851549,1372694423380), powerIntervalFromScaled (270060591309975421/1000000000000000000:ℚ) (1477276447300,1481370207390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9315771909793,9318801148743), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9373390259297,9376173031687)⟩,⟨powerIntervalFromScaled (195432028439181063/500000000000000000:ℚ) (2535240487104,2540279931651), powerIntervalFromScaled (406148432545375421/1000000000000000000:ℚ) (2681360378717,2686472428248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14773549426667,14800142116186), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14847079159059,14874144507470)⟩,⟨powerIntervalFromScaled (139629319142024579/1000000000000000000:ℚ) (563581371624,565931751775), powerIntervalFromScaled (79466545349968937/500000000000000000:ℚ) (680942331118,683595009569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1848160361878,1862529804509), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (212256886001/205579776000:ℚ) (10718219279834,10721645703039), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10759875344155,10763507483243)⟩,⟨powerIntervalFromScaled (129877223762160091/500000000000000000:ℚ) (1395649462966,1399632138355), powerIntervalFromScaled (273705403611448101/1000000000000000000:ℚ) (1506492427061,1510624339042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9373390259297,9376173031687), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933)⟩,⟨powerIntervalFromScaled (196365856977660091/500000000000000000:ℚ) (2552956564633,2558005447993), powerIntervalFromScaled (408188305665148101/1000000000000000000:ℚ) (2701056238139,2706177178344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14847079159059,14874144507470), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950)⟩,⟨powerIntervalFromScaled (139180584311051899/1000000000000000000:ℚ) (560937457046,563280643745), powerIntervalFromScaled (79364738423189909/500000000000000000:ℚ) (679668315924,682317880341)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (61/128:ℚ) (1987473316004,2002258324019)⟩ ![
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10759875344155,10763507483243), powerIntervalFromScaled (71005465213/68526592000:ℚ) (10801618541582,10805457576049)⟩,⟨powerIntervalFromScaled (263337288798362771/1000000000000000000:ℚ) (1423860245325,1427882074645), powerIntervalFromScaled (277495134525798611/1000000000000000000:ℚ) (1537060735136,1541231686328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9489204114756,9491486601558)⟩,⟨powerIntervalFromScaled (394734386247462771/1000000000000000000:ℚ) (2571996540112,2577055369225), powerIntervalFromScaled (410362572768798611/1000000000000000000:ℚ) (2722099723906,2727229933394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14994729301212,15022748856749)⟩,⟨powerIntervalFromScaled (138597906902501389/1000000000000000000:ℚ) (557510220789,559844055884), powerIntervalFromScaled (158391839271637229/1000000000000000000:ℚ) (677557371742,680201768817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (1987473316004,2002258324019), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (71005465213/68526592000:ℚ) (10801618541582,10805457576049), powerIntervalFromScaled (106698075229/102789888000:ℚ) (10843448898551,10847496009826)⟩,⟨powerIntervalFromScaled (66766444347463769/250000000000000000:ℚ) (1453406218044,1457468186298), powerIntervalFromScaled (140715106862310437/500000000000000000:ℚ) (1569005654534,1573216462037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9489204114756,9491486601558), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9547399815844,9549428470427)⟩,⟨powerIntervalFromScaled (99218132832438769/250000000000000000:ℚ) (2592373682915,2597442930236), powerIntervalFromScaled (206335828203610437/500000000000000000:ℚ) (2744504346007,2749644165523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14994729301212,15022748856749), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838)⟩,⟨powerIntervalFromScaled (68940431119189563/500000000000000000:ℚ) (553301758887,555624068878), powerIntervalFromScaled (39479929877836231/250000000000000000:ℚ) (674609107239,677246271339)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (106698075229/102789888000:ℚ) (10843448898551,10847496009826), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (266718850726012629/1000000000000000000:ℚ) (1450648969340,1454707228899), powerIntervalFromScaled (146964930463129971/500000000000000000:ℚ) (1671840059201,1676172862620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9547399815844,9549428470427), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (393314369153312629/1000000000000000000:ℚ) (2558491429243,2563543224932), powerIntervalFromScaled (211767384598479971/500000000000000000:ℚ) (2850680515026,2855862312089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15068849863648,15097350978838), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (64305117791720029/500000000000000000:ℚ) (499808260399,501979901552), powerIntervalFromScaled (164812900617387371/1000000000000000000:ℚ) (718054909138,720796809202)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (107457584867/102789888000:ℚ) (11011642449178,11016533720580)⟩,⟨powerIntervalFromScaled (10995618536542701/40000000000000000:ℚ) (1516030400029,1520174588701), powerIntervalFromScaled (151420802669617359/500000000000000000:ℚ) (1746402561954,1750818055190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9782110042014,9783098618228)⟩,⟨powerIntervalFromScaled (15929358945950701/40000000000000000:ℚ) (2605375027410,2610450800623), powerIntervalFromScaled (214570899958317359/500000000000000000:ℚ) (2905978787404,2911180165994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15367303830316,15397761024146)⟩,⟨powerIntervalFromScaled (63094755090132641/500000000000000000:ℚ) (486125336417,488257137579), powerIntervalFromScaled (6529290677721299/40000000000000000:ℚ) (708017195832,710735245103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (107457584867/102789888000:ℚ) (11011642449178,11016533720580), powerIntervalFromScaled (53918669843/51394944000:ℚ) (11096262866186,11101583356343)⟩,⟨powerIntervalFromScaled (283651823769234979/1000000000000000000:ℚ) (1587131958132,1591364960749), powerIntervalFromScaled (39042875583542379/125000000000000000:ℚ) (1827019593581,1831519306935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9782110042014,9783098618228), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605)⟩,⟨powerIntervalFromScaled (403702503743034979/1000000000000000000:ℚ) (2657803918058,2662905059057), powerIntervalFromScaled (54412030673092379/125000000000000000:ℚ) (2967060210519,2972281449048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15367303830316,15397761024146), powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581)⟩,⟨powerIntervalFromScaled (15402891680682621/125000000000000000:ℚ) (469522509802,471605217005), powerIntervalFromScaled (161106652654565021/1000000000000000000:ℚ) (694589123755,697274943038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (53918669843/51394944000:ℚ) (11096262866186,11101583356343), powerIntervalFromScaled (7214472967/6852659200:ℚ) (11181232657149,11186987145669)⟩,⟨powerIntervalFromScaled (73251595489839343/250000000000000000:ℚ) (1664172398859,1668496429231), powerIntervalFromScaled (161218607975339761/500000000000000000:ℚ) (1913913016584,1918497741506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605), powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019817360485,10019908775577)⟩,⟨powerIntervalFromScaled (102428554742139343/250000000000000000:ℚ) (2715819289265,2720946757070), powerIntervalFromScaled (221000603241389761/500000000000000000:ℚ) (3034059722593,3039300653254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15517714904025,15549168120581), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15668916175715,15701377464211)⟩,⟨powerIntervalFromScaled (59853993916610239/500000000000000000:ℚ) (450085560756,452109708464), powerIntervalFromScaled (39608162473710657/250000000000000000:ℚ) (677812413802,680457435697)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (7214472967/6852659200:ℚ) (11181232657149,11186987145669), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11266552030919,11272745312726)⟩,⟨powerIntervalFromScaled (302957502946827577/1000000000000000000:ℚ) (1747378991947,1751795537014), powerIntervalFromScaled (83281829901594781/250000000000000000:ℚ) (2007312430974,2011982165583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019817360485,10019908775577), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819)⟩,⟨powerIntervalFromScaled (416235209137527577/1000000000000000000:ℚ) (2779194316077,2784348493590), powerIntervalFromScaled (112317212318194781/250000000000000000:ℚ) (3107212568056,3112472555257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15668916175715,15701377464211), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567)⟩,⟨powerIntervalFromScaled (28910258062555219/250000000000000000:ℚ) (427923679288,429879567794), powerIntervalFromScaled (155206935837272423/1000000000000000000:ℚ) (657747352712,660342788245)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11266552030919,11272745312726), powerIntervalFromScaled (18226059827/17131648000:ℚ) (11438240359258,11445325673485)⟩,⟨powerIntervalFromScaled (19053856984916627/62500000000000000:ℚ) (1763446454634,1767880194713), powerIntervalFromScaled (364874082598607151/1000000000000000000:ℚ) (2292796996263,2297688700843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494)⟩,⟨powerIntervalFromScaled (25697072291110377/62500000000000000:ℚ) (2729764093723,2734897620625), powerIntervalFromScaled (477597111423007151/1000000000000000000:ℚ) (3397534327704,3402845912679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819)⟩,⟨powerIntervalFromScaled (90561538897992849/1000000000000000000:ℚ) (299414432833,300938425326), powerIntervalFromScaled (10430516442170873/62500000000000000:ℚ) (731301842785,734074908042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (18226059827/17131648000:ℚ) (11438240359258,11445325673485), powerIntervalFromScaled (550579343/513949440:ℚ) (11611329509948,11619326219152)⟩,⟨powerIntervalFromScaled (163852457933752697/500000000000000000:ℚ) (1959761459276,1964388719705), powerIntervalFromScaled (390542735341681357/1000000000000000000:ℚ) (2532196446043,2537234250768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343)⟩,⟨powerIntervalFromScaled (213420872324202697/500000000000000000:ℚ) (2883254396997,2888447914745), powerIntervalFromScaled (496304363563181357/1000000000000000000:ℚ) (3593683633633,3599009548617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16127267172580,16162825421819), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811)⟩,⟨powerIntervalFromScaled (78359945990518643/1000000000000000000:ℚ) (242359521054,243667639656), powerIntervalFromScaled (78905251199197303/500000000000000000:ℚ) (673927652783,676563142416)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11611329509948,11619326219152), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11961716865804,11971594936900)⟩,⟨powerIntervalFromScaled (335300366778244619/1000000000000000000:ℚ) (2026469316923,2031155699896), powerIntervalFromScaled (46667390660010067/100000000000000000:ℚ) (3284620402425,3289916363523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176)⟩,⟨powerIntervalFromScaled (419621212750644619/1000000000000000000:ℚ) (2812282972536,2817450261051), powerIntervalFromScaled (56530793779430067/100000000000000000:ℚ) (4346410531550,4351654308530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530)⟩,⟨powerIntervalFromScaled (1587278681069933/100000000000000000:ℚ) (23521288119,23728196772), powerIntervalFromScaled (178286981984755381/1000000000000000000:ℚ) (805403427791,808344577616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11961716865804,11971594936900), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12317727179891,12329565510251)⟩,⟨powerIntervalFromScaled (98244976945896923/250000000000000000:ℚ) (2555313790440,2560363916244), powerIntervalFromScaled (33473000652015047/62500000000000000:ℚ) (4016468926757,4021774066057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365)⟩,⟨powerIntervalFromScaled (115451583768046923/250000000000000000:ℚ) (3234693276090,3239980548802), powerIntervalFromScaled (38715417921015047/62500000000000000:ℚ) (4967675430010,4972707279638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37350734873403077/250000000000000000:ℚ) (622127622321,624632826194)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12317727179891,12329565510251), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12679373386691,12693251827634)⟩,⟨powerIntervalFromScaled (460679268753741579/1000000000000000000:ℚ) (3223167297152,3228452406260), powerIntervalFromScaled (122909819795544007/200000000000000000:ℚ) (4910404002687,4915460320370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796)⟩,⟨powerIntervalFromScaled (513329575837541579/1000000000000000000:ℚ) (3775186010288,3780511359278), powerIntervalFromScaled (136600591869604007/200000000000000000:ℚ) (5729538333075,5734157835574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111225221488358421/1000000000000000000:ℚ) (404264512995,406145688914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12679373386691,12693251827634), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13046668277351,13062667625421)⟩,⟨powerIntervalFromScaled (107712887994238153/200000000000000000:ℚ) (4049338368282,4054639102376), powerIntervalFromScaled (703761907402666567/1000000000000000000:ℚ) (5985701351734,5990148248073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892)⟩,⟨powerIntervalFromScaled (114870744384818153/200000000000000000:ℚ) (4448383518634,4453600866650), powerIntervalFromScaled (756118448157266567/1000000000000000000:ℚ) (6647226069744,6651155443075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135618088667066567/1000000000000000000:ℚ) (540087328147,542373146137)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13046668277351,13062667625421), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13419624503143,13437826491569)⟩,⟨powerIntervalFromScaled (19587197866889641/31250000000000000:ℚ) (5053942028919,5058935223644), powerIntervalFromScaled (160668425007049283/200000000000000000:ℚ) (7262328759472,7265691194748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650)⟩,⟨powerIntervalFromScaled (5039301094002879/7812500000000000:ℚ) (5270226171262,5275113166570), powerIntervalFromScaled (167785171708109283/200000000000000000:ℚ) (7737009988695,7739883041033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41047329773309283/200000000000000000:ℚ) (989285618882,992602850276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13419624503143,13437826491569), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (456708774842962769/500000000000000000:ℚ) (8760817404815,8762494728071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (465775030366262769/500000000000000000:ℚ) (9016033289044,9017384772778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (142315938517512769/500000000000000000:ℚ) (1595149145994,1599391869546)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T33Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T33Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T33Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T33Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T33Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T33Pack4Fast.wy smallRowParametersB7T33Pack4Fast.wz smallRowParametersB7T33Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T34Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9779570273129/8000000000000:ℚ),(3030218273129/8000000000000:ℚ),(-201979/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8260290791969,8267535942571), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5921011013029,5935262406701)⟩,⟨powerIntervalFromScaled (296050550651337231/500000000000000000:ℚ) (4650601983400,4655756991624), powerIntervalFromScaled (34736269167491609/31250000000000000:ℚ) (11668187569581,11670796590977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (7344457243/12848736000:ℚ) (2954448854581,2971019369310)⟩,⟨powerIntervalFromScaled (147722442728937231/500000000000000000:ℚ) (1684443386547,1688790499633), powerIntervalFromScaled (22739357821266609/31250000000000000:ℚ) (6284932307226,6289157544257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (298356143/535364000:ℚ) (2795548863136,2811941164164)⟩,⟨powerIntervalFromScaled (139777443156687231/500000000000000000:ℚ) (1553755919573,1557947819377), powerIntervalFromScaled (22739357821266609/31250000000000000:ℚ) (6284932307226,6289157544257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5921011013029,5935262406701), powerIntervalFromScaled (527248807/803046000:ℚ) (3996316700476,4013166202411)⟩,⟨powerIntervalFromScaled (683312423975833433/1000000000000000000:ℚ) (5733331071767,5737948137672), powerIntervalFromScaled (1118901789152958421/1000000000000000000:ℚ) (11780768045213,11783566208000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7344457243/12848736000:ℚ) (2954448854581,2971019369310), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1806766420337,1821003232657)⟩,⟨powerIntervalFromScaled (464357395961933433/1000000000000000000:ℚ) (3260829657435,3266121616462), powerIntervalFromScaled (822477485413858421/1000000000000000000:ℚ) (7516413480370,7519519360192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2795548863136,2811941164164), powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445)⟩,⟨powerIntervalFromScaled (440551624598533433/1000000000000000000:ℚ) (3019534779069,3024771624096), powerIntervalFromScaled (806569664899258421/1000000000000000000:ℚ) (7304991433113,7308311676568)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (3996316700476,4013166202411), powerIntervalFromScaled (846107177/1606092000:ℚ) (2472907165078,2488807250476)⟩,⟨powerIntervalFromScaled (48183188718447453/62500000000000000:ℚ) (6838312445904,6842074167196), powerIntervalFromScaled (1124236759772855381/1000000000000000000:ℚ) (11862795373703,11865732331244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1806766420337,1821003232657), powerIntervalFromScaled (85843723/251936000:ℚ) (956471262724,966824713257)⟩,⟨powerIntervalFromScaled (38705464328734953/62500000000000000:ℚ) (4965809811218,4970842473003), powerIntervalFromScaled (905020462797455381/1000000000000000000:ℚ) (8643413911264,8645237536252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1568708706703,1582094715445), powerIntervalFromScaled (31885837/107072800:ℚ) (713087268872,721777760186)⟩,⟨powerIntervalFromScaled (37184314367159953/62500000000000000:ℚ) (4683315147826,4688458861120), powerIntervalFromScaled (881129611076255381/1000000000000000000:ℚ) (8312133571792,8314357487900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2472907165078,2488807250476), powerIntervalFromScaled (31885837/80304600:ℚ) (1335085652036,1347474498223)⟩,⟨powerIntervalFromScaled (854521793936118643/1000000000000000000:ℚ) (7948023717478,7950665544030), powerIntervalFromScaled (45108675583041299/40000000000000000:ℚ) (11916400137833,11919428242777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/251936000:ℚ) (956471262724,966824713257), powerIntervalFromScaled (723704047/3212184000:ℚ) (388166524431,393994784729)⟩,⟨powerIntervalFromScaled (759829881175618643/1000000000000000000:ℚ) (6694944071326,6698832313883), powerIntervalFromScaled (39020745434165299/40000000000000000:ℚ) (9644395321951,9644900654029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (713087268872,721777760186), powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771)⟩,⟨powerIntervalFromScaled (741498072950018643/1000000000000000000:ℚ) (6460303125895,6464388814651), powerIntervalFromScaled (38040557621881299/40000000000000000:ℚ) (9292546768889,9293533445878)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1335085652036,1347474498223), powerIntervalFromScaled (429326303/1606092000:ℚ) (563504293769,570988102181)⟩,⟨powerIntervalFromScaled (466727839297770029/500000000000000000:ℚ) (9042988903199,9044305357313), powerIntervalFromScaled (564760628528314671/500000000000000000:ℚ) (11944222878742,11947298430454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (388166524431,393994784729), powerIntervalFromScaled (1411602503/12848736000:ℚ) (81106823024,82918009910)⟩,⟨powerIntervalFromScaled (442607965760520029/500000000000000000:ℚ) (8368506177102,8370663304129), powerIntervalFromScaled (517086642853614671/500000000000000000:ℚ) (10502374397307,10503120427395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (204848442175,208534726771), powerIntervalFromScaled (20502227/535364000:ℚ) (8152129768,8422471803)⟩,⟨powerIntervalFromScaled (438960231097720029/500000000000000000:ℚ) (8267946292344,8270222174476), powerIntervalFromScaled (507813639955714671/500000000000000000:ℚ) (10228772333644,10229107628019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (563504293769,570988102181), powerIntervalFromScaled (110467933/803046000:ℚ) (132410020913,135062845791)⟩,⟨powerIntervalFromScaled (31459522313391259/31250000000000000:ℚ) (10097952926648,10098095569033), powerIntervalFromScaled (564936401832985033/500000000000000000:ℚ) (11949645983939,11952730794762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411602503/12848736000:ℚ) (81106823024,82918009910), powerIntervalFromScaled (11935197/2141456000:ℚ) (122051338,128552744)⟩,⟨powerIntervalFromScaled (15522669635356567/15625000000000000:ℚ) (9904472723553,9904610295118), powerIntervalFromScaled (540532897219435033/500000000000000000:ℚ) (11204194116106,11206040414188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8152129768,8422471803), powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805)⟩,⟨powerIntervalFromScaled (30871696101772509/31250000000000000:ℚ) (9823650358436,9823903285406), powerIntervalFromScaled (536808120314085033/500000000000000000:ℚ) (11091748743405,11093414356790)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (132410020913,135062845791), powerIntervalFromScaled (12240313/100380750:ℚ) (101809838860,103974856394)⟩,⟨powerIntervalFromScaled (265402477231123149/250000000000000000:ℚ) (10911274891622,10912653973717), powerIntervalFromScaled (570598142289662769/500000000000000000:ℚ) (12124740036115,12128125703665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (122051338,128552744), powerIntervalFromScaled (379754819/1606092000:ℚ) (431258499059,437522445985)⟩,⟨powerIntervalFromScaled (257063787491348149/250000000000000000:ℚ) (10414819842193,10415433295409), powerIntervalFromScaled (563838897433212769/500000000000000000:ℚ) (11915797536404,11918824614759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (54378009250,55694366805), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (242230728220023149/250000000000000000:ℚ) (9549285924200,9549923228458), powerIntervalFromScaled (561126099537612769/500000000000000000:ℚ) (11832261047285,11835146242562)⟩⟩])

private theorem firstLRChecked : firstLR.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (101809838860,103974856394), powerIntervalFromScaled (80847089/321218400:ℚ) (494178060337,501042794263)⟩,⟨powerIntervalFromScaled (10775857205737/10000000000000:ℚ) (11151620647700,11153382262346), powerIntervalFromScaled (1129882285191729711/1000000000000000000:ℚ) (11949792260647,11952877321263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (431258499059,437522445985), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1026002363260,1036774669131)⟩,⟨powerIntervalFromScaled (10240125330869/10000000000000:ℚ) (10352195407372,10352714688190), powerIntervalFromScaled (1096937419171829711/1000000000000000000:ℚ) (11444949838470,11447188486263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963)⟩,⟨powerIntervalFromScaled (9236689617037/10000000000000:ℚ) (8904822503901,8906317274007), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (494178060337,501042794263), powerIntervalFromScaled (306312941/803046000:ℚ) (1223224947194,1235071444004)⟩,⟨powerIntervalFromScaled (1016301486481484029/1000000000000000000:ℚ) (10238678802356,10239028784844), powerIntervalFromScaled (283488699850601851/250000000000000000:ℚ) (12012673202254,12015865883894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1026002363260,1036774669131), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1904401316897,1918944142747)⟩,⟨powerIntervalFromScaled (947914216607184029/1000000000000000000:ℚ) (9248334383781,9249380198519), powerIntervalFromScaled (270193092277526851/250000000000000000:ℚ) (11199758339294,11201597478533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2025320376047,2040210382963), powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699)⟩,⟨powerIntervalFromScaled (797145721611984029/1000000000000000000:ℚ) (7180644013134,7184086218857), powerIntervalFromScaled (245210141957851851/250000000000000000:ℚ) (9721353242424,9721750796336)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1223224947194,1235071444004), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1722725130405,1736679130537)⟩,⟨powerIntervalFromScaled (504469046749214967/500000000000000000:ℚ) (10130648218899,10130838780898), powerIntervalFromScaled (1095735423216121403/1000000000000000000:ℚ) (11426660563444,11428869145978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1904401316897,1918944142747), powerIntervalFromScaled (4497381843/8565824000:ℚ) (2454796761036,2470663705613)⟩,⟨powerIntervalFromScaled (467769817995414967/500000000000000000:ℚ) (9072496233395,9073774208742), powerIntervalFromScaled (1027617786245821403/1000000000000000000:ℚ) (10405404262149,10406003521563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3409758559062,3426629092699), powerIntervalFromScaled (144618763/214145600:ℚ) (4249558005494,4266272647726)⟩,⟨powerIntervalFromScaled (377989370889764967/500000000000000000:ℚ) (6645431964625,6649362874755), powerIntervalFromScaled (877082062029321403/1000000000000000000:ℚ) (8256414474617,8258703862544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1722725130405,1736679130537), powerIntervalFromScaled (821016319/1606092000:ℚ) (2315833798529,2331425671789)⟩,⟨powerIntervalFromScaled (983870324981820711/1000000000000000000:ℚ) (9765251216124,9765586896972), powerIntervalFromScaled (34051367969446241/31250000000000000:ℚ) (11334113128253,11336170227417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4497381843/8565824000:ℚ) (2454796761036,2470663705613), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3081494001402,3098178659611)⟩,⟨powerIntervalFromScaled (907195026199620711/1000000000000000000:ℚ) (8673769508753,8675555525942), powerIntervalFromScaled (15881822061862183/15625000000000000:ℚ) (10240664634197,10241017562711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4249558005494,4266272647726), powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822)⟩,⟨powerIntervalFromScaled (696426548778520711/1000000000000000000:ℚ) (5894780408382,5899290419226), powerIntervalFromScaled (6538753808698279/7812500000000000:ℚ) (7710545770963,7713447239940)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2315833798529,2331425671789), powerIntervalFromScaled (74016923/128487360:ℚ) (3004871839716,3021490600192)⟩,⟨powerIntervalFromScaled (479228566373235329/500000000000000000:ℚ) (9398982640819,9399825706948), powerIntervalFromScaled (1083654480449163723/1000000000000000000:ℚ) (11243351787105,11245261391705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3081494001402,3098178659611), powerIntervalFromScaled (968151347/1511616000:ℚ) (3785941221654,3802846969777)⟩,⟨powerIntervalFromScaled (440160747893985329/500000000000000000:ℚ) (8300999506392,8303236548678), powerIntervalFromScaled (1007088460161863723/1000000000000000000:ℚ) (10103568367332,10103719229032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5190226205247,5205863433822), powerIntervalFromScaled (862020773/1070728000:ℚ) (6233444348211,6246974033810)⟩,⟨powerIntervalFromScaled (317954394692335329/500000000000000000:ℚ) (5161707205982,5166649124545), powerIntervalFromScaled (796215239777363723/1000000000000000000:ℚ) (7168403031158,7171857075628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3004871839716,3021490600192), powerIntervalFromScaled (257351689/401523000:ℚ) (3791928832375,3808833707129)⟩,⟨powerIntervalFromScaled (29150326952410139/31250000000000000:ℚ) (9033859259050,9035187590428), powerIntervalFromScaled (538893783404879971/500000000000000000:ℚ) (11154667813591,11156434326695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3785941221654,3802846969777), powerIntervalFromScaled (747574441/1070728000:ℚ) (4569473059688,4585918880923)⟩,⟨powerIntervalFromScaled (26721935784303889/31250000000000000:ℚ) (7955907681428,7958540710563), powerIntervalFromScaled (499840314307979971/500000000000000000:ℚ) (9995334871970,9995341621085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6233444348211,6246974033810), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (2244481282629783/3906250000000000:ℚ) (4451025468850,4456242086855), powerIntervalFromScaled (377465157980129971/500000000000000000:ℚ) (6631972988169,6635915404682)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3791928832375,3808833707129), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4678908810646,4695238734820)⟩,⟨powerIntervalFromScaled (36280798479582701/40000000000000000:ℚ) (8671324475319,8673113527373), powerIntervalFromScaled (268014425520944781/250000000000000000:ℚ) (11068268939633,11069897032374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4569473059688,4585918880923), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5433328679294,5448554148827)⟩,⟨powerIntervalFromScaled (33267536823554701/40000000000000000:ℚ) (7639697525600,7642674422215), powerIntervalFromScaled (248575819838119781/250000000000000000:ℚ) (9916889971179,9917009735319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8633686649702,8639506982385)⟩,⟨powerIntervalFromScaled (20503725489322701/40000000000000000:ℚ) (3767276774527,3772602415825), powerIntervalFromScaled (178293232094919781/250000000000000000:ℚ) (6102990670423,6107353202524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4678908810646,4695238734820), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5667563343023,5682344919274)⟩,⟨powerIntervalFromScaled (55072486698735377/62500000000000000:ℚ) (8312549423829,8314772849263), powerIntervalFromScaled (1066475890202881357/1000000000000000000:ℚ) (10984305941355,10985800454109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5433328679294,5448554148827), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6378665736561,6391835344810)⟩,⟨powerIntervalFromScaled (50638171539135377/62500000000000000:ℚ) (7353214927546,7356487046168), powerIntervalFromScaled (991033903338081357/1000000000000000000:ℚ) (9869291646179,9869479548259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8633686649702,8639506982385), powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748)⟩,⟨powerIntervalFromScaled (28127262070772877/62500000000000000:ℚ) (3114968340110,3120230200521), powerIntervalFromScaled (670998106297281357/1000000000000000000:ℚ) (5583022222117,5587733049300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5667563343023,5682344919274), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6759516271100,6771670555943)⟩,⟨powerIntervalFromScaled (855292804873944619/1000000000000000000:ℚ) (7958501909253,7961132041117), powerIntervalFromScaled (106105052329260067/100000000000000000:ℚ) (10902889179040,10904255052253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6378665736561,6391835344810), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7406571411832,7416778356070)⟩,⟨powerIntervalFromScaled (790782024861244619/1000000000000000000:ℚ) (7097057936236,7100580378430), powerIntervalFromScaled (98994028393880067/100000000000000000:ℚ) (9853385947803,9853596545340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993551287994,9993580859748), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973)⟩,⟨powerIntervalFromScaled (386292776970944619/1000000000000000000:ℚ) (2492043208588,2497058884498), powerIntervalFromScaled (62845172879550067/100000000000000000:ℚ) (5073523529456,5078507652068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6759516271100,6771670555943), powerIntervalFromScaled (144618763/160609200:ℚ) (7956282727642,7964631098912)⟩,⟨powerIntervalFromScaled (207368337229371923/250000000000000000:ℚ) (7609992078330,7613000318371), powerIntervalFromScaled (65986754368915047/62500000000000000:ℚ) (10824099438256,10825341662781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7406571411832,7416778356070), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8518071285499,8524340827177)⟩,⟨powerIntervalFromScaled (193375594022746923/250000000000000000:ℚ) (6871657290239,6875388958738), powerIntervalFromScaled (61942659739340047/62500000000000000:ℚ) (9869999440373,9870186331658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11454500417527,11461670834973), powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737)⟩,⟨powerIntervalFromScaled (80502162083746923/250000000000000000:ℚ) (1910197982049,1914779191212), powerIntervalFromScaled (36643103453746297/62500000000000000:ℚ) (4584072825700,4589249775193)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7956282727642,7964631098912), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9259284092695,9262553382160)⟩,⟨powerIntervalFromScaled (803749113301141579/1000000000000000000:ℚ) (7267704118410,7271061257558), powerIntervalFromScaled (210138708840524007/200000000000000000:ℚ) (10747995334546,10749118915365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8518071285499,8524340827177), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9714136592057,9715429054243)⟩,⟨powerIntervalFromScaled (758461546092841579/1000000000000000000:ℚ) (6677338818242,6681242293167), powerIntervalFromScaled (198902937683384007/200000000000000000:ℚ) (9919970328027,9920085671184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286)⟩,⟨powerIntervalFromScaled (257249881188541579/1000000000000000000:ℚ) (1376034937181,1379989903424), powerIntervalFromScaled (108796074015184007/200000000000000000:ℚ) (4108962532903,4114254292991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9259284092695,9262553382160), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10666687009583,10669859981638)⟩,⟨powerIntervalFromScaled (155569040869898153/200000000000000000:ℚ) (6928090262665,6931770537299), powerIntervalFromScaled (1045770836802266567/1000000000000000000:ℚ) (10674618542533,10675628471961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9714136592057,9715429054243), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10990903692597,10995690229782)⟩,⟨powerIntervalFromScaled (149052435907018153/200000000000000000:ℚ) (6508266699258,6512313015115), powerIntervalFromScaled (1000285586866066567/1000000000000000000:ℚ) (10004166173014,10004172211683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14701415053852,14727545703286), powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171)⟩,⟨powerIntervalFromScaled (38414396639238153/200000000000000000:ℚ) (897972648145,901109963206), powerIntervalFromScaled (501557740686566567/1000000000000000000:ℚ) (3649387556506,3654714678393)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10666687009583,10669859981638), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12178213627309,12189278011448)⟩,⟨powerIntervalFromScaled (11744455933633883/15625000000000000:ℚ) (6589856439052,6593834606446), powerIntervalFromScaled (208268050362409283/200000000000000000:ℚ) (10608712535874,10609621009129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10990903692597,10995690229782), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12351584538730,12363611798821)⟩,⟨powerIntervalFromScaled (22944118781727141/31250000000000000:ℚ) (6367777591361,6371937775549), powerIntervalFromScaled (201783716702129283/200000000000000000:ℚ) (10130362460889,10130552603404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16489543282370,16527592193171), powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547)⟩,⟨powerIntervalFromScaled (3953882741958391/31250000000000000:ℚ) (488010262039,490147584305), powerIntervalFromScaled (91810924906669283/200000000000000000:ℚ) (3206575680387,3211857570194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12178213627309,12189278011448), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (518779318634662769/500000000000000000:ℚ) (10552561755689,10553384258713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12351584538730,12363611798821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (510110773063612769/500000000000000000:ℚ) (10296337978453,10296773726666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18388794296613,18440487331547), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (208250285169462769/500000000000000000:ℚ) (2781783010784,2786938234514)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T34Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T34Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8260290791969,8267535942571), powerIntervalFromScaled (747879557/803046000:ℚ) (8562861130099,8568957492001)⟩,⟨powerIntervalFromScaled (16913189377945891/31250000000000000:ℚ) (4078561846647,4083858339894), powerIntervalFromScaled (428447874600162769/500000000000000000:ℚ) (7980300173429,7982905912436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (9207425747/12848736000:ℚ) (4836215516799,4852358368037)⟩,⟨powerIntervalFromScaled (305441919020251/1953125000000000:ℚ) (665061105934,667674717227), powerIntervalFromScaled (242617918401962769/500000000000000000:ℚ) (3477208137170,3482527467421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4411932816410,4428524311779), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5049285837608,5065138056298)⟩,⟨powerIntervalFromScaled (305441919020251/1953125000000000:ℚ) (665061105934,667674717227), powerIntervalFromScaled (253256902815012769/500000000000000000:ℚ) (3702186046496,3707513176196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8562861130099,8568957492001), powerIntervalFromScaled (25337329/26768200:ℚ) (8871331817131,8876206697842)⟩,⟨powerIntervalFromScaled (330910564527041579/1000000000000000000:ℚ) (1987829478804,1992482010073), powerIntervalFromScaled (603939915855966567/1000000000000000000:ℚ) (4787063491750,4792169208155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9207425747/12848736000:ℚ) (4836215516799,4852358368037), powerIntervalFromScaled (281975899/377904000:ℚ) (5281660630606,5297148980238)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246034144095566567/1000000000000000000:ℚ) (1289282513066,1293109984740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5049285837608,5065138056298), powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (291126818394866567/1000000000000000000:ℚ) (1648600748182,1652906804298)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8871331817131,8876206697842), powerIntervalFromScaled (49037531/50190375:ℚ) (9506043081673,9508252289094)⟩,⟨powerIntervalFromScaled (331880687386701/40000000000000000:ℚ) (9118005817,9210835987), powerIntervalFromScaled (26699057870127547/62500000000000000:ℚ) (2886641431512,2891836137298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5281660630606,5297148980238), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6236651363509,6250173263148)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14026804058713299/40000000000000000:ℚ) (2163588456262,2168386489623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5733427028086,5748075723231), powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12219738468793299/40000000000000000:ℚ) (1768787316981,1773226725665)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9506043081673,9508252289094), powerIntervalFromScaled (265613603/267682000:ℚ) (9832317521203,9833080251171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (53101387949229971/500000000000000000:ℚ) (377877083047,379672552901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6236651363509,6250173263148), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6746491594439,6758682255828)⟩,⟨powerIntervalFromScaled (100618511817920029/500000000000000000:ℚ) (961249093158,964512438493), powerIntervalFromScaled (185554335441714671/500000000000000000:ℚ) (2350252441901,2355182375991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7244026297583,7254747670855), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273)⟩,⟨powerIntervalFromScaled (34585456795670029/500000000000000000:ℚ) (201988224518,203131994928), powerIntervalFromScaled (135185588738014671/500000000000000000:ℚ) (1479758992936,1483856027192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9832317521203,9833080251171), powerIntervalFromScaled (404540561/401523000:ℚ) (10163799035049,10164560046380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44771120663785033/500000000000000000:ℚ) (294504230329,296010313023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6746491594439,6758682255828), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (8268556440703759/31250000000000000:ℚ) (1433795976015,1437831401507), powerIntervalFromScaled (199062417001985033/500000000000000000:ℚ) (2604332021963,2609407275122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8071406621910,8079343356273), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995)⟩,⟨powerIntervalFromScaled (3070773604303759/31250000000000000:ℚ) (337337759067,338996272347), powerIntervalFromScaled (132816665628435033/500000000000000000:ℚ) (1442032328083,1446078948635)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10163799035049,10164560046380), powerIntervalFromScaled (543467519/535364000:ℚ) (10331372269711,10332924473811)⟩,⟨powerIntervalFromScaled (9678736795698149/250000000000000000:ℚ) (86522989176,87119744614), powerIntervalFromScaled (81978716092792897/1000000000000000000:ℚ) (258882412203,260254873200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7552080323335,7561812907582)⟩,⟨powerIntervalFromScaled (78956525951423149/250000000000000000:ℚ) (1856858921788,1861388489086), powerIntervalFromScaled (370550209223592897/1000000000000000000:ℚ) (2345087616455,2350014197936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8947423595403,8951989565995), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297)⟩,⟨powerIntervalFromScaled (32840514183548149/250000000000000000:ℚ) (515507381973,517724064724), powerIntervalFromScaled (203616260057392897/1000000000000000000:ℚ) (977896407836,981191890032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10331372269711,10332924473811), powerIntervalFromScaled (164264287/160609200:ℚ) (10500423927235,10502787056443)⟩,⟨powerIntervalFromScaled (47584780914358733/1000000000000000000:ℚ) (116951651002,117706935520), powerIntervalFromScaled (82434142147015971/1000000000000000000:ℚ) (260986063949,262366604808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7552080323335,7561812907582), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7831565563778,7840351277497)⟩,⟨powerIntervalFromScaled (313828358808958733/1000000000000000000:ℚ) (1839725807699,1844238319124), powerIntervalFromScaled (360363336784615971/1000000000000000000:ℚ) (2251508520523,2256371468208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9403801344350,9406453378297), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692)⟩,⟨powerIntervalFromScaled (110556080089458733/1000000000000000000:ℚ) (400716569616,402586371069), powerIntervalFromScaled (175191234683115971/1000000000000000000:ℚ) (785055867546,787951888289)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10500423927235,10502787056443), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (38823803638362769/500000000000000000:ℚ) (239147784544,240443209605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7831565563778,7840351277497), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (172266721811212769/500000000000000000:ℚ) (2108501715342,2113256452695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9872492897482,9873074064692), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (70220355126012769/500000000000000000:ℚ) (568371975778,570735344212)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (845802061/803046000:ℚ) (11191452233848,11197259122622)⟩,⟨powerIntervalFromScaled (39820438689/5000000000000:ℚ) (8588505916,8676696388), powerIntervalFromScaled (55766266731829711/1000000000000000000:ℚ) (147456057640,148358577167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9004723344240,9009054742115)⟩,⟨powerIntervalFromScaled (453569051577/2000000000000:ℚ) (1144619330395,1148215070447), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9288673917/156250000000:ℚ) (161889373086,162858224629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11191452233848,11197259122622), powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16056845512826851/250000000000000000:ℚ) (181251885774,182306809263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9004723344240,9009054742115), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (177174213722384029/1000000000000000000:ℚ) (798070584930,800995558082), powerIntervalFromScaled (70725067753026851/250000000000000000:ℚ) (1580992626214,1585218145165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11862037178823,11871375130688), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (707778111548149/250000000000000000:ℚ) (1895587383,1919243638), powerIntervalFromScaled (154786055800715971/1000000000000000000:ℚ) (655143392980,657732328876)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11725337936026,11733941493551)⟩,⟨powerIntervalFromScaled (4605928598514967/500000000000000000:ℚ) (10623273127,10729055885), powerIntervalFromScaled (63469389146521403/1000000000000000000:ℚ) (178135566981,179176849411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (100510561/100774400:ℚ) (9943013235211,9943273899553)⟩,⟨powerIntervalFromScaled (94139308298414967/500000000000000000:ℚ) (872183588347,875267708526), powerIntervalFromScaled (255592419725321403/1000000000000000000:ℚ) (1363102770908,1367039246801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830)⟩,⟨powerIntervalFromScaled (75004367589578597/1000000000000000000:ℚ) (227349110990,228597360340), powerIntervalFromScaled (83805753665435033/500000000000000000:ℚ) (735936189328,738720075003)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11725337936026,11733941493551), powerIntervalFromScaled (693778087/642436800:ℚ) (11815624080952,11824711863444)⟩,⟨powerIntervalFromScaled (34541705816320711/1000000000000000000:ℚ) (73243567018,73766516817), powerIntervalFromScaled (33143754273929357/500000000000000000:ℚ) (189807191035,190899167211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9943013235211,9943273899553), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103816191121,10104297093010)⟩,⟨powerIntervalFromScaled (206583182859720711/1000000000000000000:ℚ) (998781579348,1002116799109), powerIntervalFromScaled (122259989314679357/500000000000000000:ℚ) (1277707843319,1281517676814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13483590509114,13502175138830), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115)⟩,⟨powerIntervalFromScaled (54768874380470643/500000000000000000:ℚ) (395336113867,397188578792), powerIntervalFromScaled (161491531750779289/1000000000000000000:ℚ) (697014489546,699706157833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11815624080952,11824711863444), powerIntervalFromScaled (290094229/267682000:ℚ) (11906283739186,11915860966106)⟩,⟨powerIntervalFromScaled (11513703477407071/250000000000000000:ℚ) (111499454419,112227280947), powerIntervalFromScaled (1255529374493433/15625000000000000:ℚ) (251421095626,252764697013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103816191121,10104297093010), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10265745757520,10266986597155)⟩,⟨powerIntervalFromScaled (52735562701182071/250000000000000000:ℚ) (1029717797085,1033110718454), powerIntervalFromScaled (7860458404708741/31250000000000000:ℚ) (1331605757543,1335496451871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13764761067592,13785044239115), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033)⟩,⟨powerIntervalFromScaled (1789997167131567/15625000000000000:ℚ) (422091549636,424029201548), powerIntervalFromScaled (42367036770767929/250000000000000000:ℚ) (747875200348,750686767256)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11906283739186,11915860966106), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11997317134455,12007389041740)⟩,⟨powerIntervalFromScaled (29933644295835329/500000000000000000:ℚ) (163562028305,164538442684), powerIntervalFromScaled (24187320955668497/250000000000000000:ℚ) (329764825659,331396994730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10265745757520,10266986597155), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10429064327802,10431083602726)⟩,⟨powerIntervalFromScaled (108748916246535329/500000000000000000:ℚ) (1076798956570,1080277119935), powerIntervalFromScaled (65200770497318497/250000000000000000:ℚ) (1403887818155,1407882012294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14049062872080,14071090576033), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204)⟩,⟨powerIntervalFromScaled (29382157366681503/250000000000000000:ℚ) (438165774425,440153410842), powerIntervalFromScaled (87712880727364671/500000000000000000:ℚ) (786591594657,789491047947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11997317134455,12007389041740), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12088724489837,12099296329860)⟩,⟨powerIntervalFromScaled (76016039069374689/1000000000000000000:ℚ) (231842666757,233108985550), powerIntervalFromScaled (115506146856563723/1000000000000000000:ℚ) (427194722053,429148337511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10429064327802,10431083602726), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10593773620580,10596589953729)⟩,⟨powerIntervalFromScaled (226286676682474689/1000000000000000000:ℚ) (1140950521405,1144540053260), powerIntervalFromScaled (272331427521863723/1000000000000000000:ℚ) (1495457760665,1499575360299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14336500941652,14360319542204), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942)⟩,⟨powerIntervalFromScaled (118412233863136277/1000000000000000000:ℚ) (442986393823,444988852168), powerIntervalFromScaled (179327976838825311/1000000000000000000:ℚ) (812282426549,815238663806)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12088724489837,12099296329860), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12180506027761,12191583069290)⟩,⟨powerIntervalFromScaled (1477117597828507/15625000000000000:ℚ) (318800526960,320394105071), powerIntervalFromScaled (136654882611148101/1000000000000000000:ℚ) (546129619232,548432180702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10593773620580,10596589953729), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10759875344155,10763507483243)⟩,⟨powerIntervalFromScaled (7416971402053889/31250000000000000:ℚ) (1223296378664,1227021237131), powerIntervalFromScaled (286149969536848101/1000000000000000000:ℚ) (1607592813542,1611850509669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14627080256469,14652736488942), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950)⟩,⟨powerIntervalFromScaled (117180694052051899/1000000000000000000:ℚ) (436272138690,438253931744), powerIntervalFromScaled (2830325617265243/15625000000000000:ℚ) (824305958048,827288363573)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12180506027761,12191583069290), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (115458096585862771/1000000000000000000:ℚ) (426935140088,428887945677), powerIntervalFromScaled (80112074002629971/500000000000000000:ℚ) (689037986078,691710371950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10759875344155,10763507483243), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (250699245046862771/1000000000000000000:ℚ) (1325149935420,1329031113577), powerIntervalFromScaled (151143608182929971/500000000000000000:ℚ) (1741734252395,1746144705896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14920805758438,14948346726950), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (56902912531220029/500000000000000000:ℚ) (418039435657,419964348163), powerIntervalFromScaled (180832506296537229/1000000000000000000:ℚ) (822257054688,825235019017)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (592428771/535364000:ℚ) (12458097951450,12470722373484)⟩,⟨powerIntervalFromScaled (5178863924926701/40000000000000000:ℚ) (504705848822,506891617174), powerIntervalFromScaled (55996097079994781/250000000000000000:ℚ) (1124032643225,1127593325290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11266552030919,11272745312726)⟩,⟨powerIntervalFromScaled (9970772167958701/40000000000000000:ℚ) (1314122922996,1317987741307), powerIntervalFromScaled (89628366413844781/250000000000000000:ℚ) (2234644561616,2239495449531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567)⟩,⟨powerIntervalFromScaled (17629412466030219/250000000000000000:ℚ) (207758835824,208926766348), powerIntervalFromScaled (8355805383405299/40000000000000000:ℚ) (1015152385605,1018518310236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12458097951450,12470722373484), powerIntervalFromScaled (894763313/803046000:ℚ) (12645034195714,12658716847438)⟩,⟨powerIntervalFromScaled (11470162147710377/62500000000000000:ℚ) (840187012440,843203592599), powerIntervalFromScaled (288556976122481357/1000000000000000000:ℚ) (1627385229917,1631666453777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11266552030919,11272745312726), powerIntervalFromScaled (550579343/513949440:ℚ) (11611329509948,11619326219152)⟩,⟨powerIntervalFromScaled (17966353574497877/62500000000000000:ℚ) (1618369131465,1622639681172), powerIntervalFromScaled (407711568175581357/1000000000000000000:ℚ) (2696449060169,2701567939388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15820908245885,15854389700567), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811)⟩,⟨powerIntervalFromScaled (47724053321018643/1000000000000000000:ℚ) (117452025907,118209811593), powerIntervalFromScaled (12378360067120873/62500000000000000:ℚ) (939117652224,942337625331)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12645034195714,12658716847438), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12833472454331,12848234801031)⟩,⟨powerIntervalFromScaled (247636380365144619/1000000000000000000:ℚ) (1301566213492,1305412239121), powerIntervalFromScaled (36330343802350067/100000000000000000:ℚ) (2278393473179,2283275269173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11611329509948,11619326219152), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11961716865804,11971594936900)⟩,⟨powerIntervalFromScaled (335300366778244619/1000000000000000000:ℚ) (2026469316923,2031155699896), powerIntervalFromScaled (46667390660010067/100000000000000000:ℚ) (3284620402425,3289916363523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16436796444056,16474480401811), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530)⟩,⟨powerIntervalFromScaled (1587278681069933/100000000000000000:ℚ) (23521288119,23728196772), powerIntervalFromScaled (178286981984755381/1000000000000000000:ℚ) (805403427791,808344577616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12833472454331,12848234801031), powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737)⟩,⟨powerIntervalFromScaled (80502162083746923/250000000000000000:ℚ) (1910197982049,1914779191212), powerIntervalFromScaled (28024528223721297/62500000000000000:ℚ) (3098362021415,3103619836755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11961716865804,11971594936900), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12317727179891,12329565510251)⟩,⟨powerIntervalFromScaled (98244976945896923/250000000000000000:ℚ) (2555313790440,2560363916244), powerIntervalFromScaled (33473000652015047/62500000000000000:ℚ) (4016468926757,4021774066057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17065384888488,17107468424530), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37350734873403077/250000000000000000:ℚ) (622127622321,624632826194)⟩⟩]))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13023414468909,13039278104737), powerIntervalFromScaled (365249513/321218400:ℚ) (13214861971265,13231848618638)⟩,⟨powerIntervalFromScaled (406819589653341579/1000000000000000000:ℚ) (2687835671491,2692950666993), powerIntervalFromScaled (108796074015184007/200000000000000000:ℚ) (4108962532903,4114254292991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12317727179891,12329565510251), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12679373386691,12693251827634)⟩,⟨powerIntervalFromScaled (460679268753741579/1000000000000000000:ℚ) (3223167297152,3228452406260), powerIntervalFromScaled (122909819795544007/200000000000000000:ℚ) (4910404002687,4915460320370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111225221488358421/1000000000000000000:ℚ) (404264512995,406145688914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13214861971265,13231848618638), powerIntervalFromScaled (919243939/803046000:ℚ) (13407816683544,13425948192555)⟩,⟨powerIntervalFromScaled (100447276651558153/200000000000000000:ℚ) (3656603199242,3661930387051), powerIntervalFromScaled (650213048945266567/1000000000000000000:ℚ) (5332197478902,5337051655412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12679373386691,12693251827634), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13046668277351,13062667625421)⟩,⟨powerIntervalFromScaled (107712887994238153/200000000000000000:ℚ) (4049338368282,4054639102376), powerIntervalFromScaled (703761907402666567/1000000000000000000:ℚ) (5985701351734,5990148248073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18360811574047,18412296730055), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135618088667066567/1000000000000000000:ℚ) (540087328147,542373146137)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13407816683544,13425948192555), powerIntervalFromScaled (616909397/535364000:ℚ) (13602280318335,13621578666166)⟩,⟨powerIntervalFromScaled (594155385039813/976562500000000:ℚ) (4838970639582,4844056120274), powerIntervalFromScaled (153445456883189283/200000000000000000:ℚ) (6790373174348,6794177689773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13046668277351,13062667625421), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13419624503143,13437826491569)⟩,⟨powerIntervalFromScaled (19587197866889641/31250000000000000:ℚ) (5053942028919,5058935223644), powerIntervalFromScaled (160668425007049283/200000000000000000:ℚ) (7262328759472,7265691194748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19027723039038,19084215773968), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41047329773309283/200000000000000000:ℚ) (989285618882,992602850276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13602280318335,13621578666166), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (447575984083362769/500000000000000000:ℚ) (8506078457445,8508070295020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13419624503143,13437826491569), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (725502286620235063/1000000000000000000:ℚ) (6257732981305,6261979232846), powerIntervalFromScaled (456708774842962769/500000000000000000:ℚ) (8760817404815,8762494728071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19707481229652,19769189694999), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (142315938517512769/500000000000000000:ℚ) (1595149145994,1599391869546)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T34Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T34Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T34Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T34Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T34Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T34Pack4Fast.wy smallRowParametersB7T34Pack4Fast.wz smallRowParametersB7T34Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9048512273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2604712273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-39113/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9175636273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4783716273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-6751/20000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9363578273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4681074273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-339291/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9779570273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3030218273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-201979/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T31Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T32Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T33Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB7T34Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
