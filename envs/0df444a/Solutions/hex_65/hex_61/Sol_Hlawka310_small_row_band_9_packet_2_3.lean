-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:34.148163+00:00
-- url     : https://prove2.me/submissions/99c2b59d-bae8-45d2-b7bd-86a1b3c6c02e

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

def smallRowParametersB9T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(6484584173/6424368000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4737353273129/8000000000000:ℚ),(4215561273129/8000000000000:ℚ),(55413/200000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (334220379/1713164800:ℚ) (274482288976,279005001702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (334220379/1713164800:ℚ) (274482288976,279005001702), powerIntervalFromScaled (16511195543/51394944000:ℚ) (822409033322,831800717649)⟩,⟨powerIntervalFromScaled (110981434349065771/250000000000000000:ℚ) (3063831034476,3068999629610), powerIntervalFromScaled (349629474798297427/500000000000000000:ℚ) (5938769866676,5943181011740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558)⟩,⟨powerIntervalFromScaled (109429337351340771/250000000000000000:ℚ) (3001617130419,3006768664631), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (16511195543/51394944000:ℚ) (822409033322,831800717649), powerIntervalFromScaled (13168991753/34263296000:ℚ) (1220088834179,1231811399253)⟩,⟨powerIntervalFromScaled (300818484442179513/500000000000000000:ℚ) (4770611150528,4775644839107), powerIntervalFromScaled (181856385381960317/250000000000000000:ℚ) (6290400440594,6294556815005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558), powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725)⟩,⟨powerIntervalFromScaled (296337801668579513/500000000000000000:ℚ) (4667459345563,4672529730795), powerIntervalFromScaled (180314549178360317/250000000000000000:ℚ) (6212866514808,6217081527273)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (13168991753/34263296000:ℚ) (1220088834179,1231811399253), powerIntervalFromScaled (85498534691/205579776000:ℚ) (1451283383911,1464072017451)⟩,⟨powerIntervalFromScaled (661424175507894803/1000000000000000000:ℚ) (5476555477127,5481256099709), powerIntervalFromScaled (725236308672742527/1000000000000000000:ℚ) (6262843589036,6267020961130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384)⟩,⟨powerIntervalFromScaled (650879840814594803/1000000000000000000:ℚ) (5349847200193,5354617665645), powerIntervalFromScaled (716318247630542527/1000000000000000000:ℚ) (6150980885512,6155241713530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (85498534691/205579776000:ℚ) (1451283383911,1464072017451), powerIntervalFromScaled (5748944929/12848736000:ℚ) (1704515809244,1718279292070)⟩,⟨powerIntervalFromScaled (336818882138147831/500000000000000000:ℚ) (5624479367975,5629093177771), powerIntervalFromScaled (737133870428196209/1000000000000000000:ℚ) (6413059303745,6417120140101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (330685080919747831/500000000000000000:ℚ) (5475904044403,5480605036821), powerIntervalFromScaled (726632226487296209/1000000000000000000:ℚ) (6280410248630,6284574255238)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (5748944929/12848736000:ℚ) (1704515809244,1718279292070), powerIntervalFromScaled (32822567679/68526592000:ℚ) (1980110930504,1994740415259)⟩,⟨powerIntervalFromScaled (170270270501541113/250000000000000000:ℚ) (5715232383916,5719790181421), powerIntervalFromScaled (14885936048705247/20000000000000000:ℚ) (6504033251179,6508021067547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698)⟩,⟨powerIntervalFromScaled (166737017415566113/250000000000000000:ℚ) (5543304574101,5547966718730), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (32822567679/68526592000:ℚ) (1980110930504,1994740415259), powerIntervalFromScaled (10495228721/20557977600:ℚ) (2278375709614,2293745484610)⟩,⟨powerIntervalFromScaled (683754278892018721/1000000000000000000:ℚ) (5747936417006,5752473525030), powerIntervalFromScaled (186681274512962687/250000000000000000:ℚ) (6534965244383,6538927819272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (641311372939718721/1000000000000000000:ℚ) (5235673647411,5240503388417), powerIntervalFromScaled (176614780664137687/250000000000000000:ℚ) (6028052265569,6032401462469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698), powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774)⟩,⟨powerIntervalFromScaled (667611967275618721/1000000000000000000:ℚ) (5551343963569,5556001396334), powerIntervalFromScaled (183157362159712687/250000000000000000:ℚ) (6356056330481,6360161985397)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (10495228721/20557977600:ℚ) (2278375709614,2293745484610), powerIntervalFromScaled (111436871383/205579776000:ℚ) (2599601319467,2615569494391)⟩,⟨powerIntervalFromScaled (136332106591018619/200000000000000000:ℚ) (5722316450919,5726869789404), powerIntervalFromScaled (744422319871896449/1000000000000000000:ℚ) (6505630983238,6509617500928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (127446383206138619/200000000000000000:ℚ) (5187231807906,5192085631527), powerIntervalFromScaled (702054423382096449/1000000000000000000:ℚ) (5973384232751,5977771586094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767)⟩,⟨powerIntervalFromScaled (132672674263498619/200000000000000000:ℚ) (5499959262796,5504646525288), powerIntervalFromScaled (728312428647296449/1000000000000000000:ℚ) (6301574873936,6305722684664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (111436871383/205579776000:ℚ) (2599601319467,2615569494391), powerIntervalFromScaled (9826787963/17131648000:ℚ) (2944064862511,2960473988121)⟩,⟨powerIntervalFromScaled (674806073606140109/1000000000000000000:ℚ) (5638693887779,5643299061324), powerIntervalFromScaled (92174453716002571/125000000000000000:ℚ) (6416376741507,6420434947254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (89890535278665071/125000000000000000:ℚ) (6186109896280,6190344825592)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (9826787963/17131648000:ℚ) (2944064862511,2960473988121), powerIntervalFromScaled (7318002337/12092928000:ℚ) (3312030814699,3328708446206)⟩,⟨powerIntervalFromScaled (663200270923978621/1000000000000000000:ℚ) (5497989630387,5502678022721), powerIntervalFromScaled (725655906734162577/1000000000000000000:ℚ) (6268122318751,6272295681920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685)⟩,⟨powerIntervalFromScaled (615101087176078621/1000000000000000000:ℚ) (4926914559538,4931886610123), powerIntervalFromScaled (679371431659362577/1000000000000000000:ℚ) (5694347125068,5698917995830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (801675911/1284873600:ℚ) (3542456629565,3559206268202)⟩,⟨powerIntervalFromScaled (640150488724378621/1000000000000000000:ℚ) (5221874269170,5226710935744), powerIntervalFromScaled (705074200712962577/1000000000000000000:ℚ) (6010846763702,6015208045893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318002337/12092928000:ℚ) (3312030814699,3328708446206), powerIntervalFromScaled (65445311951/102789888000:ℚ) (3703752251196,3720511463147)⟩,⟨powerIntervalFromScaled (64685579715321873/100000000000000000:ℚ) (5301737165360,5306533035503), powerIntervalFromScaled (70921796324673903/100000000000000000:ℚ) (6062372473777,6066697355212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3792949580279,3809700283685), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (59707814513221873/100000000000000000:ℚ) (4718047458489,4723100248154), powerIntervalFromScaled (66112608668873903/100000000000000000:ℚ) (5472960675006,5477663337083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3542456629565,3559206268202), powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419)⟩,⟨powerIntervalFromScaled (62120527742601873/100000000000000000:ℚ) (4998295832216,5003237370703), powerIntervalFromScaled (68617538176013903/100000000000000000:ℚ) (5777606751066,5782124859528)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (65445311951/102789888000:ℚ) (3703752251196,3720511463147), powerIntervalFromScaled (17982474031/25697472000:ℚ) (4559423030470,4575729031328)⟩,⟨powerIntervalFromScaled (145456786418344511/250000000000000000:ℚ) (4543535969557,4548646140299), powerIntervalFromScaled (703900449415315623/1000000000000000000:ℚ) (5996276804303,6000648265730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (137629829691294511/250000000000000000:ℚ) (4191832026662,4197028429089), powerIntervalFromScaled (678244927171515623/1000000000000000000:ℚ) (5680598740911,5685178158046)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (17982474031/25697472000:ℚ) (4559423030470,4575729031328), powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928)⟩,⟨powerIntervalFromScaled (87705332822473787/500000000000000000:ℚ) (792275244961,795142717993), powerIntervalFromScaled (335873848476612769/500000000000000000:ℚ) (5601507235563,5606134894233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928), powerIntervalFromScaled (30951642377/25697472000:ℚ) (15029250427722,15057235882670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (378033588267/1000000000000:ℚ) (2424498335190,2429398433135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (30951642377/25697472000:ℚ) (15029250427722,15057235882670), powerIntervalFromScaled (22795956309/17131648000:ℚ) (18693408427985,18746883546732)⟩,⟨powerIntervalFromScaled (243616158316778621/1000000000000000000:ℚ) (1278389542089,1282142013317), powerIntervalFromScaled (693584029208115623/1000000000000000000:ℚ) (5868695662710,5873154091101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (817756618110515623/1000000000000000000:ℚ) (7459786215286,7462901930665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (22795956309/17131648000:ℚ) (18693408427985,18746883546732), powerIntervalFromScaled (748724531/513949440:ℚ) (22795527526559,22881456392152)⟩,⟨powerIntervalFromScaled (123628991582641113/250000000000000000:ℚ) (3585391856883,3590635925479), powerIntervalFromScaled (128765175111240071/125000000000000000:ℚ) (10441112564409,10441755708649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (137500768332516113/250000000000000000:ℚ) (4186107480080,4191304947565), powerIntervalFromScaled (134984074888490071/125000000000000000:ℚ) (11182575766352,11184359435899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (154438347080366113/250000000000000000:ℚ) (4957890531583,4962849521080), powerIntervalFromScaled (147641121479715071/125000000000000000:ℚ) (12739715856370,12744118422405)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (748724531/513949440:ℚ) (22795527526559,22881456392152), powerIntervalFromScaled (52076496791/34263296000:ℚ) (25013222417592,25118157026148)⟩,⟨powerIntervalFromScaled (832004129908894803/1000000000000000000:ℚ) (7649853169420,7652773911028), powerIntervalFromScaled (1138697911434096209/1000000000000000000:ℚ) (12079494552639,12082751426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335)⟩,⟨powerIntervalFromScaled (981738806276794803/1000000000000000000:ℚ) (9735116308790,9735488707096), powerIntervalFromScaled (1304202007452796209/1000000000000000000:ℚ) (14715477131646,14723591247634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (52076496791/34263296000:ℚ) (25013222417592,25118157026148), powerIntervalFromScaled (81357037273/51394944000:ℚ) (27343219790492,27469098122114)⟩,⟨powerIntervalFromScaled (485380175284429513/500000000000000000:ℚ) (9576947616635,9577537510533), powerIntervalFromScaled (325299064267860317/250000000000000000:ℚ) (14666173142516,14674189797844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (508060481214979513/500000000000000000:ℚ) (10235343349028,10235683096680), powerIntervalFromScaled (335586389012185317/250000000000000000:ℚ) (15345621392849,15355001665859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335), powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656)⟩,⟨powerIntervalFromScaled (567399918908779513/500000000000000000:ℚ) (12019393878723,12022548979042), powerIntervalFromScaled (370481087606410317/250000000000000000:ℚ) (17720428999266,17734901863051)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (81357037273/51394944000:ℚ) (27343219790492,27469098122114), powerIntervalFromScaled (22127515551/13705318400:ℚ) (28550605300309,28687701635570)⟩,⟨powerIntervalFromScaled (579164547806411281/500000000000000000:ℚ) (12383588011059,12387366340738), powerIntervalFromScaled (670048671025597427/500000000000000000:ℚ) (15308251685176,15317555823478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101)⟩,⟨powerIntervalFromScaled (668692530447861281/500000000000000000:ℚ) (15263206190278,15272418729107), powerIntervalFromScaled (764356034352147427/500000000000000000:ℚ) (18540015832016,18556355234647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (22127515551/13705318400:ℚ) (28550605300309,28687701635570), powerIntervalFromScaled (169198658719/102789888000:ℚ) (29786390964897,29935212873615)⟩,⟨powerIntervalFromScaled (1230987474859282697/1000000000000000000:ℚ) (13529383681981,13535220622539), powerIntervalFromScaled (141941274470028327/100000000000000000:ℚ) (16643667027492,16655770495644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101), powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971)⟩,⟨powerIntervalFromScaled (1417820257034782697/1000000000000000000:ℚ) (16616513083508,16628558061446), powerIntervalFromScaled (161609814873588327/100000000000000000:ℚ) (20101376273931,20121413144369)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (169198658719/102789888000:ℚ) (29786390964897,29935212873615), powerIntervalFromScaled (20287170683/12092928000:ℚ) (31050681387411,31211743923481)⟩,⟨powerIntervalFromScaled (6519065819095019/5000000000000000:ℚ) (14709095931835,14717197420593), powerIntervalFromScaled (1498957771827269573/1000000000000000000:ℚ) (18017464296228,18032607497171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (6696898906895519/5000000000000000:ℚ) (15296330420944,15305610299034), powerIntervalFromScaled (1532007424791469573/1000000000000000000:ℚ) (18598176138668,18614649993031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971), powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047)⟩,⟨powerIntervalFromScaled (7493013506274019/5000000000000000:ℚ) (18011256708478,18026385828333), powerIntervalFromScaled (1703898599383869573/1000000000000000000:ℚ) (21709281426413,21733307344947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (20287170683/12092928000:ℚ) (31050681387411,31211743923481), powerIntervalFromScaled (14640270241/8565824000:ℚ) (32343579559601,32517405166864)⟩,⟨powerIntervalFromScaled (344198486975565771/250000000000000000:ℚ) (15921764555532,15932334905337), powerIntervalFromScaled (1578718474710665429/1000000000000000000:ℚ) (19428675168543,19447096918392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (352380704692940771/250000000000000000:ℚ) (16475255619076,16486997351220), powerIntervalFromScaled (1608749016145865429/1000000000000000000:ℚ) (19968553670750,19988269055001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047), powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473)⟩,⟨powerIntervalFromScaled (394930207732140771/250000000000000000:ℚ) (19446620460939,19465084869031), powerIntervalFromScaled (1792100163471565429/1000000000000000000:ℚ) (23362910858442,23391217005735)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (14640270241/8565824000:ℚ) (32343579559601,32517405166864), powerIntervalFromScaled (709217555741/411159552000:ℚ) (33000788309585,33181193653210)⟩,⟨powerIntervalFromScaled (1478341998787543383/1000000000000000000:ℚ) (17658155261186,17672488487107), powerIntervalFromScaled (198946308083046549/125000000000000000:ℚ) (19659157567845,19678128999218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473), powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351)⟩,⟨powerIntervalFromScaled (1689587459817143383/1000000000000000000:ℚ) (21444570335367,21467927468121), powerIntervalFromScaled (226155292059809049/125000000000000000:ℚ) (23688672034442,23717841508420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (709217555741/411159552000:ℚ) (33000788309585,33181193653210), powerIntervalFromScaled (357851069957/205579776000:ℚ) (33665186916258,33852305337227)⟩,⟨powerIntervalFromScaled (189454888976637153/125000000000000000:ℚ) (18309850812693,18325660700411), powerIntervalFromScaled (1630890362655614823/1000000000000000000:ℚ) (20369552045339,20390241830856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535)⟩,⟨powerIntervalFromScaled (216389002753662153/125000000000000000:ℚ) (22215433704925,22240751212968), powerIntervalFromScaled (1852899031686414823/1000000000000000000:ℚ) (24524634960062,24556049010710)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (357851069957/205579776000:ℚ) (33665186916258,33852305337227), powerIntervalFromScaled (240728908029/137053184000:ℚ) (34336787824163,34530753561983)⟩,⟨powerIntervalFromScaled (194121323980331523/125000000000000000:ℚ) (18969488026706,18986826356771), powerIntervalFromScaled (1670254890454304101/1000000000000000000:ℚ) (21088594655780,21111059805420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (197443821045844023/125000000000000000:ℚ) (19443571866763,19462029026287), powerIntervalFromScaled (1695454248097304101/1000000000000000000:ℚ) (21552964714756,21576595141230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481)⟩,⟨powerIntervalFromScaled (221589561977294023/125000000000000000:ℚ) (22996256455115,23023598679531), powerIntervalFromScaled (1896647054504104101/1000000000000000000:ℚ) (25371376517988,25405105651238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (240728908029/137053184000:ℚ) (34336787824163,34530753561983), powerIntervalFromScaled (36433565413/20557977600:ℚ) (35015603386846,35216551574172)⟩,⟨powerIntervalFromScaled (1590335102464441411/1000000000000000000:ℚ) (19636966203278,19655884541200), powerIntervalFromScaled (1709662582914431581/1000000000000000000:ℚ) (21816183294318,21840480609769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1615278598746041411/1000000000000000000:ℚ) (20086550726263,20106551650288), powerIntervalFromScaled (1733170417769231581/1000000000000000000:ℚ) (22253866601625,22279282860676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327)⟩,⟨powerIntervalFromScaled (1814399622397741411/1000000000000000000:ℚ) (23786953947085,23816385148714), powerIntervalFromScaled (1940485022829931581/1000000000000000000:ℚ) (26228811444990,26264926104040)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (36433565413/20557977600:ℚ) (35015603386846,35216551574172), powerIntervalFromScaled (735155892433/411159552000:ℚ) (35701645868326,35909712525674)⟩,⟨powerIntervalFromScaled (1627731338841874201/1000000000000000000:ℚ) (20312187228385,20332736923562), powerIntervalFromScaled (874556004849870529/500000000000000000:ℚ) (22552218363850,22578404436993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1650998440010174201/1000000000000000000:ℚ) (20735877511027,20757467320583), powerIntervalFromScaled (885443785210120529/500000000000000000:ℚ) (22961754851466,22989006800733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327), powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538)⟩,⟨powerIntervalFromScaled (1856160173996474201/1000000000000000000:ℚ) (24587443901730,24619028259906), powerIntervalFromScaled (992205794393070529/500000000000000000:ℚ) (27096856774831,27135427338432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (735155892433/411159552000:ℚ) (35701645868326,35909712525674), powerIntervalFromScaled (123606746101/68526592000:ℚ) (36394927444531,36610249475062)⟩,⟨powerIntervalFromScaled (1665158026455095951/1000000000000000000:ℚ) (20995055432286,21017287617030), powerIntervalFromScaled (447150443470822793/250000000000000000:ℚ) (23296602641428,23324733852920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1686708713344195951/1000000000000000000:ℚ) (21391445312379,21414668787476), powerIntervalFromScaled (452151049593772793/250000000000000000:ℚ) (23676519940143,23705657093211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514)⟩,⟨powerIntervalFromScaled (1897996952610895951/1000000000000000000:ℚ) (25397646273472,25431447884844), powerIntervalFromScaled (507106359332122793/250000000000000000:ℚ) (27975431718424,28016528499268)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (123606746101/68526592000:ℚ) (36394927444531,36610249475062), powerIntervalFromScaled (748125060779/411159552000:ℚ) (37095460204704,37318175389082)⟩,⟨powerIntervalFromScaled (53206684997285143/31250000000000000:ℚ) (21685477458897,21709443047535), powerIntervalFromScaled (457032627656575219/250000000000000000:ℚ) (24049241154792,24079373672750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (3364078261840673/1953125000000000:ℚ) (22053149447534,22078051026741), powerIntervalFromScaled (461579706771375219/250000000000000000:ℚ) (24398054520676,24429126046201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154)⟩,⟨powerIntervalFromScaled (7577768706346971/3906250000000000:ℚ) (26217483133448,26253566010870), powerIntervalFromScaled (518131321233375219/250000000000000000:ℚ) (28864457552723,28908150795908)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (748125060779/411159552000:ℚ) (37095460204704,37318175389082), powerIntervalFromScaled (500911568577/274106368000:ℚ) (37448449533300,37674913235184)⟩,⟨powerIntervalFromScaled (1756469790368291811/1000000000000000000:ℚ) (22690339604161,22716883977652), powerIntervalFromScaled (1831837895040243821/1000000000000000000:ℚ) (24120213498104,24150536490822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1774467179002891811/1000000000000000000:ℚ) (23029297225371,23056725972014), powerIntervalFromScaled (1849103759051443821/1000000000000000000:ℚ) (24451602020934,24482818330951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533)⟩,⟨powerIntervalFromScaled (1998266529232391811/1000000000000000000:ℚ) (27372474307227,27411833042770), powerIntervalFromScaled (2078535884975143821/1000000000000000000:ℚ) (28986298901470,29030351071668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (500911568577/274106368000:ℚ) (37448449533300,37674913235184), powerIntervalFromScaled (94326205619/51394944000:ℚ) (37803256152766,38033503144094)⟩,⟨powerIntervalFromScaled (1775396734692390937/1000000000000000000:ℚ) (23046846821349,23074321551834), powerIntervalFromScaled (115715588910905029/62500000000000000:ℚ) (24496731904292,24528070369124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1792480626569390937/1000000000000000000:ℚ) (23370125677821,23398450875665), powerIntervalFromScaled (116736409406623779/62500000000000000:ℚ) (24811696282168,24843890573523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384)⟩,⟨powerIntervalFromScaled (2019461654663290937/1000000000000000000:ℚ) (27795793137330,27836370140499), powerIntervalFromScaled (131278900937717529/62500000000000000:ℚ) (29432130081350,29477501830593)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (94326205619/51394944000:ℚ) (37803256152766,38033503144094), powerIntervalFromScaled (1515703874077/822319104000:ℚ) (38159881550480,38393946711464)⟩,⟨powerIntervalFromScaled (224291315921941371/125000000000000000:ℚ) (23405215741045,23433633638751), powerIntervalFromScaled (1871069713860861673/1000000000000000000:ℚ) (24875237033728,24907604674908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449)⟩,⟨powerIntervalFromScaled (255084392288241371/125000000000000000:ℚ) (28221505613924,28263317077910), powerIntervalFromScaled (2122409505659361673/1000000000000000000:ℚ) (29880502805927,29927211404879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515703874077/822319104000:ℚ) (38159881550480,38393946711464), powerIntervalFromScaled (2029584611/1096425472:ℚ) (38518327208653,38756245527472)⟩,⟨powerIntervalFromScaled (1813271021546802219/1000000000000000000:ℚ) (23765435439446,23794809286889), powerIntervalFromScaled (945349305426016451/500000000000000000:ℚ) (25255717817290,25289128312204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1828497625006302219/1000000000000000000:ℚ) (24056266096001,24086417454067), powerIntervalFromScaled (952567681034266451/500000000000000000:ℚ) (25536704768792,25570890688517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449), powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652)⟩,⟨powerIntervalFromScaled (2061906842573302219/1000000000000000000:ℚ) (28649602680183,28692664787268), powerIntervalFromScaled (1072188504435016451/500000000000000000:ℚ) (30331407971287,30379470681680)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (2029584611/1096425472:ℚ) (38518327208653,38756245527472), powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38878594604365,39120401176861)⟩,⟨powerIntervalFromScaled (1832218071930081761/1000000000000000000:ℚ) (24127495111265,24157837663207), powerIntervalFromScaled (1910335957214549447/1000000000000000000:ℚ) (25638163302634,25672630301763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1846500858743581761/1000000000000000000:ℚ) (24401553428108,24432634409028), powerIntervalFromScaled (1923809041117849447/1000000000000000000:ℚ) (25901593861123,25936793341612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151)⟩,⟨powerIntervalFromScaled (2083156631441481761/1000000000000000000:ℚ) (29080075388186,29124404309689), powerIntervalFromScaled (2166364778243549447/1000000000000000000:ℚ) (30784836580939,30834270655493)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38878594604365,39120401176861), powerIntervalFromScaled (383789406649/205579776000:ℚ) (39240685209613,39486415238982)⟩,⟨powerIntervalFromScaled (185117153481391549/100000000000000000:ℚ) (24491384066847,24522708050261), powerIntervalFromScaled (964990799148094107/500000000000000000:ℚ) (26022562651392,26058099778242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (186450037346201549/100000000000000000:ℚ) (24748302610468,24780324185278), powerIntervalFromScaled (971240338948944107/500000000000000000:ℚ) (26268056285772,26304281100512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377)⟩,⟨powerIntervalFromScaled (210442437041991549/100000000000000000:ℚ) (29512914896311,29558526792536), powerIntervalFromScaled (1094186334517844107/500000000000000000:ℚ) (31240779743238,31291602425589)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (383789406649/205579776000:ℚ) (39240685209613,39486415238982), powerIntervalFromScaled (513880736923/274106368000:ℚ) (39604600491341,39854289287838)⟩,⟨powerIntervalFromScaled (1870131268024517269/1000000000000000000:ℚ) (24857091729443,24889409843474), powerIntervalFromScaled (1949635381096065943/1000000000000000000:ℚ) (26408905136490,26445525987540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1882496014637317269/1000000000000000000:ℚ) (25096501608484,25129474705112), powerIntervalFromScaled (1961150106218465943/1000000000000000000:ℚ) (26636079755034,26673341634292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377), powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080)⟩,⟨powerIntervalFromScaled (2125709926524117269/1000000000000000000:ℚ) (29948112466747,29995023486927), powerIntervalFromScaled (2210400538120265943/1000000000000000000:ℚ) (31699228668959,31751457193581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (513880736923/274106368000:ℚ) (39604600491341,39854289287838), powerIntervalFromScaled (774063397471/411159552000:ℚ) (39970341911484,40224024892120)⟩,⟨powerIntervalFromScaled (1889097130896178687/1000000000000000000:ℚ) (25224607632507,25257932548436), powerIntervalFromScaled (1969297154234295739/1000000000000000000:ℚ) (26797180139546,26834898284188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1900487629309978687/1000000000000000000:ℚ) (25446138496013,25480073999276), powerIntervalFromScaled (1979817161569895739/1000000000000000000:ℚ) (27005652088423,27043962719223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373)⟩,⟨powerIntervalFromScaled (2147013168246778687/1000000000000000000:ℚ) (30385659463043,30433885745290), powerIntervalFromScaled (2232448243959595739/1000000000000000000:ℚ) (32160174668928,32213826261063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (774063397471/411159552000:ℚ) (39970341911484,40224024892120), powerIntervalFromScaled (310922275823/164463820800:ℚ) (40337910927003,40595623615248)⟩,⟨powerIntervalFromScaled (1908068984244770353/1000000000000000000:ℚ) (25593921417135,25628265778345), powerIntervalFromScaled (994483383961015417/500000000000000000:ℚ) (27187377148344,27226206128829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1918475066057470353/1000000000000000000:ℚ) (25797201453038,25832110204632), powerIntervalFromScaled (999240840545765417/500000000000000000:ℚ) (27376761210361,27416132236452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771)⟩,⟨powerIntervalFromScaled (2168333965531170353/1000000000000000000:ℚ) (30825547347767,30875105019027), powerIntervalFromScaled (1127257823287165417/500000000000000000:ℚ) (32623609151705,32678701027294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (310922275823/164463820800:ℚ) (40337910927003,40595623615248), powerIntervalFromScaled (65045665137/34263296000:ℚ) (40707308989928,40969087015414)⟩,⟨powerIntervalFromScaled (1927046690341358111/1000000000000000000:ℚ) (25965022829575,26000399251521), powerIntervalFromScaled (1004322036967038249/500000000000000000:ℚ) (27579485754432,27619439085813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1936458174967758111/1000000000000000000:ℚ) (26149678763415,26185571561916), powerIntervalFromScaled (1008571751772188249/500000000000000000:ℚ) (27749395148008,27789838169838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771), powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237)⟩,⟨powerIntervalFromScaled (2189672189745458111/1000000000000000000:ℚ) (31267767680257,31318672856253), powerIntervalFromScaled (1138301303758188249/500000000000000000:ℚ) (33089523621399,33146072987009)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (65045665137/34263296000:ℚ) (40707308989928,40969087015414), powerIntervalFromScaled (1567580547461/822319104000:ℚ) (41078537547386,41344416645618)⟩,⟨powerIntervalFromScaled (1946030112886393717/1000000000000000000:ℚ) (26337901718828,26374322789005), powerIntervalFromScaled (507082231395144103/250000000000000000:ℚ) (27973495650760,28014586820844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1954436807612293717/1000000000000000000:ℚ) (26503558812681,26540446413540), powerIntervalFromScaled (508950617320544103/250000000000000000:ℚ) (28123542029107,28165068603802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220)⟩,⟨powerIntervalFromScaled (2211027713656393717/1000000000000000000:ℚ) (31712312114407,31764580899599), powerIntervalFromScaled (574677247460194103/250000000000000000:ℚ) (33557909675504,33615933728262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (1567580547461/822319104000:ℚ) (41078537547386,41344416645618), powerIntervalFromScaled (787032565817/411159552000:ℚ) (41451598041646,41721614053709)⟩,⟨powerIntervalFromScaled (98250955849210491/50000000000000000:ℚ) (26712548034317,26750026312227), powerIntervalFromScaled (2048021177679650117/1000000000000000000:ℚ) (28369396629410,28411639098705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (98620540851060491/50000000000000000:ℚ) (26858830085953,26896723201497), powerIntervalFromScaled (2054458420223050117/1000000000000000000:ℚ) (28499190079909,28541811721245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220), powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701)⟩,⟨powerIntervalFromScaled (111620020570240491/50000000000000000:ℚ) (32159172396554,32212820884090), powerIntervalFromScaled (2320834658078850117/1000000000000000000:ℚ) (34028759002824,34088274930353)⟩⟩])

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (787032565817/411159552000:ℚ) (41451598041646,41721614053709), powerIntervalFromScaled (3154614847441/1644638208000:ℚ) (41638815714466,41910913656764)⟩,⟨powerIntervalFromScaled (996595801628337151/500000000000000000:ℚ) (27271417216690,27310486500245), powerIntervalFromScaled (2048743973965634767/1000000000000000000:ℚ) (28383961066264,28426246041113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701), powerIntervalFromScaled (101461051961/51394944000:ℚ) (44348601615706,44651260142198)⟩,⟨powerIntervalFromScaled (1131484096309587151/500000000000000000:ℚ) (32801667868760,32857315636782), powerIntervalFromScaled (2322778622509034767/1000000000000000000:ℚ) (34070225769797,34129873532504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (3154614847441/1644638208000:ℚ) (41638815714466,41910913656764), powerIntervalFromScaled (526849905269/274106368000:ℚ) (41826491910153,42100680782419)⟩,⟨powerIntervalFromScaled (50068383410010639/25000000000000000:ℚ) (27461558396368,27501172733160), powerIntervalFromScaled (257318704212679771/125000000000000000:ℚ) (28581776956456,28624640303562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (44348601615706,44651260142198), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228)⟩,⟨powerIntervalFromScaled (56842848163110639/25000000000000000:ℚ) (33028470920718,33084828761633), powerIntervalFromScaled (291726053172792271/125000000000000000:ℚ) (34305801355429,34366199451415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (526849905269/274106368000:ℚ) (41826491910153,42100680782419), powerIntervalFromScaled (3167584015787/1644638208000:ℚ) (42014626807640,42290915622722)⟩,⟨powerIntervalFromScaled (1006140208207766257/500000000000000000:ℚ) (27652138803467,27692301343101), powerIntervalFromScaled (1034178517611413441/500000000000000000:ℚ) (28780056870077,28823501912390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892)⟩,⟨powerIntervalFromScaled (1142231955493916257/500000000000000000:ℚ) (33255851722288,33312923682772), powerIntervalFromScaled (1172421473119913441/500000000000000000:ℚ) (34541984648039,34603137337586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (3167584015787/1644638208000:ℚ) (42014626807640,42290915622722), powerIntervalFromScaled (79351714999/41115955200:ℚ) (42203220585563,42481618369408)⟩,⟨powerIntervalFromScaled (505456706719358271/250000000000000000:ℚ) (27843157215120,27883871103678), powerIntervalFromScaled (16625329288033669/8000000000000000:ℚ) (28978799569344,29022829626392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959)⟩,⟨powerIntervalFromScaled (573804532675558271/250000000000000000:ℚ) (33483809272680,33541599397975), powerIntervalFromScaled (18847057350074469/8000000000000000:ℚ) (34778774643785,34840686185968)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (79351714999/41115955200:ℚ) (42203220585563,42481618369408), powerIntervalFromScaled (1060184394711/548212736000:ℚ) (42392273422260,42672789213896)⟩,⟨powerIntervalFromScaled (2031374551444295883/1000000000000000000:ℚ) (28034612414229,28075880794273), powerIntervalFromScaled (2087976993607475177/1000000000000000000:ℚ) (29178003822177,29222622210068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959), powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862)⟩,⟨powerIntervalFromScaled (2305976570441495883/1000000000000000000:ℚ) (33712342576419,33770854910329), powerIntervalFromScaled (2366926076704075177/1000000000000000000:ℚ) (35016170344080,35078844996760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (1060184394711/548212736000:ℚ) (42392273422260,42672789213896), powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42581785495776,42864428347294)⟩,⟨powerIntervalFromScaled (1020461786928065417/500000000000000000:ℚ) (28226503189395,28268329199962), powerIntervalFromScaled (262223689460228221/125000000000000000:ℚ) (29377668402149,29422878433564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704)⟩,⟨powerIntervalFromScaled (1158369607529765417/500000000000000000:ℚ) (33941450643286,34000689228175), powerIntervalFromScaled (297246831740353221/125000000000000000:ℚ) (35254170755543,35317612775366)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42581785495776,42864428347294), powerIntervalFromScaled (3193522352479/1644638208000:ℚ) (42771756983863,43056535960398)⟩,⟨powerIntervalFromScaled (1025236938967193509/500000000000000000:ℚ) (28418828334869,28461215111471), powerIntervalFromScaled (2107603709962426619/1000000000000000000:ℚ) (29577792088414,29623597072608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704), powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255)⟩,⟨powerIntervalFromScaled (1163753024744893509/500000000000000000:ℚ) (34171132488260,34231101365051), powerIntervalFromScaled (2389027884348126619/1000000000000000000:ℚ) (35492774889930,35556988532321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (3193522352479/1644638208000:ℚ) (42771756983863,43056535960398), powerIntervalFromScaled (15686308513/8061952000:ℚ) (42962188063978,43249112243694)⟩,⟨powerIntervalFromScaled (1030012723790525261/500000000000000000:ℚ) (28611586650479,28654537325102), powerIntervalFromScaled (423483911854054527/200000000000000000:ℚ) (29778373665662,29824776908458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958)⟩,⟨powerIntervalFromScaled (1169138529372175261/500000000000000000:ℚ) (34401387131463,34462090339631), powerIntervalFromScaled (480017150399334527/200000000000000000:ℚ) (35731981764100,35796971283261)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (15686308513/8061952000:ℚ) (42962188063978,43249112243694), powerIntervalFromScaled (128259660833/65785528320:ℚ) (43153078913289,43442157387359)⟩,⟨powerIntervalFromScaled (1034789133388940297/500000000000000000:ℚ) (28804776941578,28848294642679), powerIntervalFromScaled (425447409302231943/200000000000000000:ℚ) (29979411924050,30026416727838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926)⟩,⟨powerIntervalFromScaled (1174526113956740297/500000000000000000:ℚ) (34632213598105,34693655175682), powerIntervalFromScaled (482229648193571943/200000000000000000:ℚ) (35971790399946,36037560048850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (128259660833/65785528320:ℚ) (43153078913289,43442157387359), powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43344429708670,43635671581262)⟩,⟨powerIntervalFromScaled (64972884987055287/31250000000000000:ℚ) (28998398018978,29042485871485), powerIntervalFromScaled (2137056154674995369/1000000000000000000:ℚ) (30180905659147,30228515322882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926), powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946)⟩,⟨powerIntervalFromScaled (9218091961580739/3906250000000000:ℚ) (34863610918432,34925794901996), powerIntervalFromScaled (2422215335443395369/1000000000000000000:ℚ) (36212199824347,36278753854738)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43344429708670,43635671581262), powerIntervalFromScaled (1073153563057/548212736000:ℚ) (43536240626708,43829655014964)⟩,⟨powerIntervalFromScaled (130542974384015059/62500000000000000:ℚ) (29192448698903,29237109824212), powerIntervalFromScaled (2146876866834783797/1000000000000000000:ℚ) (30382853671871,30431071491070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946), powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479)⟩,⟨powerIntervalFromScaled (148163436671396309/62500000000000000:ℚ) (35095578127671,35158508552350), powerIntervalFromScaled (2433287019686283797/1000000000000000000:ℚ) (36453209069110,36520551731497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1073153563057/548212736000:ℚ) (43536240626708,43829655014964), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049122031335287231/500000000000000000:ℚ) (29386927802921,29432165318897), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190701273483387231/500000000000000000:ℚ) (35328114265975,35391795165444), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (7588043039/25697472000:ℚ) (683166630263,691551059384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (7588043039/25697472000:ℚ) (683166630263,691551059384), powerIntervalFromScaled (21292850629/51394944000:ℚ) (1439095127260,1451832013596)⟩,⟨powerIntervalFromScaled (95480651950390771/250000000000000000:ℚ) (2460914579677,2465835895023), powerIntervalFromScaled (329195257733947427/500000000000000000:ℚ) (5440005634333,5444726836315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334)⟩,⟨powerIntervalFromScaled (93389198631940771/250000000000000000:ℚ) (2382789619706,2387664457831), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (21292850629/51394944000:ℚ) (1439095127260,1451832013596), powerIntervalFromScaled (48702465809/102789888000:ℚ) (1933397826413,1947893554076)⟩,⟨powerIntervalFromScaled (265014376701029513/500000000000000000:ℚ) (3966511876853,3971741633283), powerIntervalFromScaled (166439233033510317/250000000000000000:ℚ) (5528889794062,5533560345563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950)⟩,⟨powerIntervalFromScaled (259287473007329513/500000000000000000:ℚ) (3842275358088,3847515768923), powerIntervalFromScaled (164356392863835317/250000000000000000:ℚ) (5428395985502,5433123651227)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (48702465809/102789888000:ℚ) (1933397826413,1947893554076), powerIntervalFromScaled (103521696169/205579776000:ℚ) (2210610250051,2225828349250)⟩,⟨powerIntervalFromScaled (585248542327994803/1000000000000000000:ℚ) (4582506116568,4587604288823), powerIntervalFromScaled (653905409449342527/1000000000000000000:ℚ) (5386109422316,5390860331827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011)⟩,⟨powerIntervalFromScaled (572052493751894803/1000000000000000000:ℚ) (4432778313577,4437919971885), powerIntervalFromScaled (642483422974942527/1000000000000000000:ℚ) (5249617329142,5254440019544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (103521696169/205579776000:ℚ) (2210610250051,2225828349250), powerIntervalFromScaled (1370480759/2569747200:ℚ) (2508196689871,2524014031755)⟩,⟨powerIntervalFromScaled (296532145153897831/500000000000000000:ℚ) (4671918731486,4676987596920), powerIntervalFromScaled (661201183814196209/1000000000000000000:ℚ) (5473866239067,5478568387692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (648033765321996209/1000000000000000000:ℚ) (5315806427171,5320594932060)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1370480759/2569747200:ℚ) (2508196689871,2524014031755), powerIntervalFromScaled (115755225271/205579776000:ℚ) (2826392520384,2842672793324)⟩,⟨powerIntervalFromScaled (149071961049916113/250000000000000000:ℚ) (4708953794566,4714009804392), powerIntervalFromScaled (13278574287451247/20000000000000000:ℚ) (5506788168193,5511471505638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224)⟩,⟨powerIntervalFromScaled (144800664227416113/250000000000000000:ℚ) (4513713512703,4518832544070), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (115755225271/205579776000:ℚ) (2826392520384,2842672793324), powerIntervalFromScaled (60935994911/102789888000:ℚ) (3165422825048,3182016992241)⟩,⟨powerIntervalFromScaled (594927128128918721/1000000000000000000:ℚ) (4693309494569,4698370985646), powerIntervalFromScaled (165524234765962687/250000000000000000:ℚ) (5484671388130,5489367393831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (641311372939718721/1000000000000000000:ℚ) (5235673647411,5240503388417), powerIntervalFromScaled (176614780664137687/250000000000000000:ℚ) (6028052265569,6032401462469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085)⟩,⟨powerIntervalFromScaled (575692012344518721/1000000000000000000:ℚ) (4473917935541,4479048353173), powerIntervalFromScaled (161257434074112687/250000000000000000:ℚ) (5279950418318,5284757588842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (60935994911/102789888000:ℚ) (3165422825048,3182016992241), powerIntervalFromScaled (127988754373/205579776000:ℚ) (3525503356876,3542250076085)⟩,⟨powerIntervalFromScaled (117798494957138619/200000000000000000:ℚ) (4625269336218,4630353799049), powerIntervalFromScaled (655717608328496449/1000000000000000000:ℚ) (5407865832253,5412604841669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (127446383206138619/200000000000000000:ℚ) (5187231807906,5192085631527), powerIntervalFromScaled (702054423382096449/1000000000000000000:ℚ) (5973384232751,5977771586094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212)⟩,⟨powerIntervalFromScaled (113493723314598619/200000000000000000:ℚ) (4381133910857,4386288909516), powerIntervalFromScaled (636492828586496449/1000000000000000000:ℚ) (5178470569724,5183328680325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (127988754373/205579776000:ℚ) (3525503356876,3542250076085), powerIntervalFromScaled (33526379731/51394944000:ℚ) (3906841366351,3923567376600)⟩,⟨powerIntervalFromScaled (578496734758240109/1000000000000000000:ℚ) (4505702527437,4510823891220), powerIntervalFromScaled (80600678248390071/125000000000000000:ℚ) (5277276110303,5282084659129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561)⟩,⟨powerIntervalFromScaled (554543964362140109/1000000000000000000:ℚ) (4236544514791,4241732216374), powerIntervalFromScaled (77910322681590071/125000000000000000:ℚ) (5022660735654,5027591525874)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (33526379731/51394944000:ℚ) (3906841366351,3923567376600), powerIntervalFromScaled (73169524013/102789888000:ℚ) (4734080530796,4750199427813)⟩,⟨powerIntervalFromScaled (521051172763278621/1000000000000000000:ℚ) (3869029235554,3874267829328), powerIntervalFromScaled (64973690808153903/100000000000000000:ℚ) (5336168853929,5340946605214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (574242317208878621/1000000000000000000:ℚ) (4457516903143,4462651866941), powerIntervalFromScaled (69973008339073903/100000000000000000:ℚ) (5944599162306,5949006320752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836)⟩,⟨powerIntervalFromScaled (491814909160978621/1000000000000000000:ℚ) (3556901742202,3562144633990), powerIntervalFromScaled (62577406643143903/100000000000000000:ℚ) (5051932545986,5056850200783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (73169524013/102789888000:ℚ) (4734080530796,4750199427813), powerIntervalFromScaled (19821572141/25697472000:ℚ) (5648653447358,5663337635109)⟩,⟨powerIntervalFromScaled (118266571323819511/250000000000000000:ℚ) (3361124144876,3366350012816), powerIntervalFromScaled (600867621455315623/1000000000000000000:ℚ) (4761727698986,4766764673895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (571593488122915623/1000000000000000000:ℚ) (4427598368790,4432741403978)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19821572141/25697472000:ℚ) (5648653447358,5663337635109), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (281412327632212769/500000000000000000:ℚ) (4329006466707,4334174050997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (32055101243/25697472000:ℚ) (16227618362561,16263531419241)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4986631419241/10000000000000:ℚ) (3629273692740,3634518943715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6030728045111/10000000000000:ℚ) (4787204240454,4792231727537)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (32055101243/25697472000:ℚ) (16227618362561,16263531419241), powerIntervalFromScaled (4130998061/3023232000:ℚ) (19811980805329,19873928988102)⟩,⟨powerIntervalFromScaled (363452951800678621/1000000000000000000:ℚ) (2289494560451,2294309100543), powerIntervalFromScaled (806288573345115623/1000000000000000000:ℚ) (7307891748475,7311158331912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846)⟩,⟨powerIntervalFromScaled (467143699984578621/1000000000000000000:ℚ) (3300005393956,3305222661807), powerIntervalFromScaled (934420217819515623/1000000000000000000:ℚ) (9059227969020,9060503439967)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (4130998061/3023232000:ℚ) (19811980805329,19873928988102), powerIntervalFromScaled (1172565589/822319104:ℚ) (21750633746226,21827946623726)⟩,⟨powerIntervalFromScaled (133807112585418619/200000000000000000:ℚ) (5568595133181,5573242399153), powerIntervalFromScaled (115596303005915071/125000000000000000:ℚ) (8923275700566,8924724318086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248)⟩,⟨powerIntervalFromScaled (122533086438438619/200000000000000000:ℚ) (4898522441765,4903506220350), powerIntervalFromScaled (108863507612440071/125000000000000000:ℚ) (8176405210408,8178751195380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009)⟩,⟨powerIntervalFromScaled (159233794198718619/200000000000000000:ℚ) (7174673870265,7178069075009), powerIntervalFromScaled (133220161034452571/125000000000000000:ℚ) (10970657123938,10972107436119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172565589/822319104:ℚ) (21750633746226,21827946623726), powerIntervalFromScaled (19085932897/12848736000:ℚ) (23788006085513,23882323168879)⟩,⟨powerIntervalFromScaled (200059624538666113/250000000000000000:ℚ) (7228154127510,7231498116706), powerIntervalFromScaled (269397126997537687/250000000000000000:ℚ) (11148188223258,11149917406676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (186701962916566113/250000000000000000:ℚ) (6536020182687,6539981893031), powerIntervalFromScaled (256813257133862687/250000000000000000:ℚ) (10398850945640,10399431300535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698)⟩,⟨powerIntervalFromScaled (235017821487666113/250000000000000000:ℚ) (9139142297857,9140314633461), powerIntervalFromScaled (308027979068012687/250000000000000000:ℚ) (13547363224811,13553233606108)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (19085932897/12848736000:ℚ) (23788006085513,23882323168879), powerIntervalFromScaled (158804227727/102789888000:ℚ) (25924867855158,26037882811561)⟩,⟨powerIntervalFromScaled (931251985804294803/1000000000000000000:ℚ) (9014520922384,9015853654042), powerIntervalFromScaled (1230670489975396209/1000000000000000000:ℚ) (13524316519732,13530144041877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757)⟩,⟨powerIntervalFromScaled (1084443481258294803/1000000000000000000:ℚ) (11251490791522,11253384109525), powerIntervalFromScaled (1399405397794996209/1000000000000000000:ℚ) (16303525220115,16314900622514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (158804227727/102789888000:ℚ) (25924867855158,26037882811561), powerIntervalFromScaled (64745044001/41115955200:ℚ) (27030841135477,27153856689212)⟩,⟨powerIntervalFromScaled (1104731159676113803/1000000000000000000:ℚ) (11558958283464,11561348101859), powerIntervalFromScaled (317418028445310317/250000000000000000:ℚ) (14152205233393,14159220175982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756)⟩,⟨powerIntervalFromScaled (1058927227780613803/1000000000000000000:ℚ) (10868482113209,10869773783104), powerIntervalFromScaled (306437123033910317/250000000000000000:ℚ) (13445712088394,13451393855508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580)⟩,⟨powerIntervalFromScaled (1271945928464813803/1000000000000000000:ℚ) (14189085289420,14196171233035), powerIntervalFromScaled (361442272404510317/250000000000000000:ℚ) (17095081620607,17108166649108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (64745044001/41115955200:ℚ) (27030841135477,27153856689212), powerIntervalFromScaled (82460496139/51394944000:ℚ) (28161964480452,28295423722584)⟩,⟨powerIntervalFromScaled (586261111178679513/500000000000000000:ℚ) (12604910209123,12609074786299), powerIntervalFromScaled (53746354941575339/40000000000000000:ℚ) (15367464464801,15376889299799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (564497364022729513/500000000000000000:ℚ) (11930064286572,11933068911975), powerIntervalFromScaled (52087024498787339/40000000000000000:ℚ) (14682232046251,14690280419706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379)⟩,⟨powerIntervalFromScaled (673499714920079513/500000000000000000:ℚ) (15423068268136,15432606740486), powerIntervalFromScaled (61091587468755339/40000000000000000:ℚ) (18514929562489,18531211052592)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (82460496139/51394944000:ℚ) (28161964480452,28295423722584), powerIntervalFromScaled (335958749107/205579776000:ℚ) (29318327500809,29462679909537)⟩,⟨powerIntervalFromScaled (620101782304411281/500000000000000000:ℚ) (13676966469566,13683078910628), powerIntervalFromScaled (708797584723947427/500000000000000000:ℚ) (16612676171063,16624712889319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973)⟩,⟨powerIntervalFromScaled (711055619932761281/500000000000000000:ℚ) (16689711425903,16701914219475), powerIntervalFromScaled (804466122195747427/500000000000000000:ℚ) (19971861851863,19991585227984)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (335958749107/205579776000:ℚ) (29318327500809,29462679909537), powerIntervalFromScaled (135606852553/82231910400:ℚ) (29906001526021,30055971047041)⟩,⟨powerIntervalFromScaled (1332132419389608739/1000000000000000000:ℚ) (15176088520629,15185124446521), powerIntervalFromScaled (143148856204288327/100000000000000000:ℚ) (16850025249737,16862575280940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29534208561689,29680618154116)⟩,⟨powerIntervalFromScaled (1293607944780008739/1000000000000000000:ℚ) (14541930727754,14549702842204), powerIntervalFromScaled (139395327275038327/100000000000000000:ℚ) (16211215786590,16222395344653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151)⟩,⟨powerIntervalFromScaled (1521639200275408739/1000000000000000000:ℚ) (18415377970554,18431430122223), powerIntervalFromScaled (162674362905388327/100000000000000000:ℚ) (20294261751558,20314767718507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (135606852553/82231910400:ℚ) (29906001526021,30055971047041), powerIntervalFromScaled (171037756829/102789888000:ℚ) (30500018471042,30655719833997)⟩,⟨powerIntervalFromScaled (1366527097430482697/1000000000000000000:ℚ) (15749359848358,15759570904815), powerIntervalFromScaled (1467745029879532937/1000000000000000000:ℚ) (17474344746556,17488267645779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29534208561689,29680618154116), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1329347800997282697/1000000000000000000:ℚ) (15129967491796,15138910206127), powerIntervalFromScaled (1431602844197232937/1000000000000000000:ℚ) (16851981958860,16864536241784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196)⟩,⟨powerIntervalFromScaled (1559896858037582697/1000000000000000000:ℚ) (19092673215372,19110300647572), powerIntervalFromScaled (1666961436299432937/1000000000000000000:ℚ) (21028137311231,21050451820326)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (171037756829/102789888000:ℚ) (30500018471042,30655719833997), powerIntervalFromScaled (690267791867/411159552000:ℚ) (31100389168570,31261937880018)⟩,⟨powerIntervalFromScaled (280177575545241309/200000000000000000:ℚ) (16328653260727,16340082104544), powerIntervalFromScaled (1503977167480969573/1000000000000000000:ℚ) (18105288291502,18120631036765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504)⟩,⟨powerIntervalFromScaled (273018348934361309/200000000000000000:ℚ) (15725303655476,15735464792432), powerIntervalFromScaled (1469266832129569573/1000000000000000000:ℚ) (17500704303585,17514685877020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196), powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543)⟩,⟨powerIntervalFromScaled (319632600329161309/200000000000000000:ℚ) (19777714581084,19796970269437), powerIntervalFromScaled (1707198339833469573/1000000000000000000:ℚ) (21770460066435,21794641210199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (690267791867/411159552000:ℚ) (31100389168570,31261937880018), powerIntervalFromScaled (348192278209/205579776000:ℚ) (31707124373133,31874636711971)⟩,⟨powerIntervalFromScaled (7176064920931519/5000000000000000:ℚ) (16913830362222,16926519202431), powerIntervalFromScaled (1540183033837604853/1000000000000000000:ℚ) (18742714392693,18759523507277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (7004190528636019/5000000000000000:ℚ) (16327809428973,16339236477261), powerIntervalFromScaled (1506943407952804853/1000000000000000000:ℚ) (18157251075453,18172712172095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154)⟩,⟨powerIntervalFromScaled (8182179642810019/5000000000000000:ℚ) (20470376334231,20491312901866), powerIntervalFromScaled (1747452477255904853/1000000000000000000:ℚ) (22521101844140,22547207364679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (348192278209/205579776000:ℚ) (31707124373133,31874636711971), powerIntervalFromScaled (702501320969/411159552000:ℚ) (32320234762338,32493827775293)⟩,⟨powerIntervalFromScaled (183687585490633523/125000000000000000:ℚ) (17504756015584,17518746612834), powerIntervalFromScaled (1576360735553565429/1000000000000000000:ℚ) (19386484726451,19404806277682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (179573157027796023/125000000000000000:ℚ) (16937358495670,16950098608630), powerIntervalFromScaled (1544630789577165429/1000000000000000000:ℚ) (18821493883972,18838486401671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917)⟩,⟨powerIntervalFromScaled (209339247364246023/125000000000000000:ℚ) (21170535715051,21193205431458), powerIntervalFromScaled (1787722033215965429/1000000000000000000:ℚ) (23279937371754,23308024658994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (702501320969/411159552000:ℚ) (32320234762338,32493827775293), powerIntervalFromScaled (8857726069/5139494400:ℚ) (32939730938093,33119522435274)⟩,⟨powerIntervalFromScaled (375937321348740771/250000000000000000:ℚ) (18101298164409,18116631830496), powerIntervalFromScaled (1612508424762126843/1000000000000000000:ℚ) (20036463969570,20056343567756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (368082902126665771/250000000000000000:ℚ) (17553827806194,17567927800625), powerIntervalFromScaled (1582327239356326843/1000000000000000000:ℚ) (19493307500369,19511883000410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917), powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026)⟩,⟨powerIntervalFromScaled (428248883409315771/250000000000000000:ℚ) (21878072778953,21902527558959), powerIntervalFromScaled (1828005237337326843/1000000000000000000:ℚ) (24046844126314,24076970216380)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (8857726069/5139494400:ℚ) (32939730938093,33119522435274), powerIntervalFromScaled (714734850071/411159552000:ℚ) (33565623427791,33751731978308)⟩,⟨powerIntervalFromScaled (1537957136636743383/1000000000000000000:ℚ) (18703327670068,18720045267590), powerIntervalFromScaled (206078037146771549/125000000000000000:ℚ) (20692519644789,20714002442311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318)⟩,⟨powerIntervalFromScaled (1751279012733643383/1000000000000000000:ℚ) (22592870250265,22619161653130), powerIntervalFromScaled (233537545284396549/125000000000000000:ℚ) (24821702195086,24853923768819)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (714734850071/411159552000:ℚ) (33565623427791,33751731978308), powerIntervalFromScaled (84446262629/48371712000:ℚ) (33880971560090,34070283336696)⟩,⟨powerIntervalFromScaled (1586419919020225761/1000000000000000000:ℚ) (19566687783125,19585438214861), powerIntervalFromScaled (1652688162602514823/1000000000000000000:ℚ) (20766753398682,20788419492434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33605920915299,33792438038550)⟩,⟨powerIntervalFromScaled (1558113054411925761/1000000000000000000:ℚ) (19060924051927,19078476863289), powerIntervalFromScaled (1624903632787914823/1000000000000000000:ℚ) (20260881723120,20281306321669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318), powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362)⟩,⟨powerIntervalFromScaled (1803860169020625761/1000000000000000000:ℚ) (23586240284024,23615137600119), powerIntervalFromScaled (1874470279469114823/1000000000000000000:ℚ) (24941023264770,24973570626502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (84446262629/48371712000:ℚ) (33880971560090,34070283336696), powerIntervalFromScaled (360425807311/205579776000:ℚ) (34197922685472,34390467613116)⟩,⟨powerIntervalFromScaled (200457179607949653/125000000000000000:ℚ) (19876693882038,19896187665941), powerIntervalFromScaled (835276373179825439/500000000000000000:ℚ) (21094065016947,21116543809236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33605920915299,33792438038550), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (197019046548062153/125000000000000000:ℚ) (19382757561075,19401070266923), powerIntervalFromScaled (821793379831875439/500000000000000000:ℚ) (20600615436098,20621871833832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580)⟩,⟨powerIntervalFromScaled (227896615721637153/125000000000000000:ℚ) (23954437789815,23984316343245), powerIntervalFromScaled (947225939003025439/500000000000000000:ℚ) (25328675328465,25362286732417)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (360425807311/205579776000:ℚ) (34197922685472,34390467613116), powerIntervalFromScaled (289563998759/164463820800:ℚ) (34516478099416,34712286196716)⟩,⟨powerIntervalFromScaled (162088409869038843/100000000000000000:ℚ) (20188021683230,20208268948856), powerIntervalFromScaled (1688408153927604101/1000000000000000000:ℚ) (21422802184989,21446104528291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658)⟩,⟨powerIntervalFromScaled (159419049829308843/100000000000000000:ℚ) (19706248317183,19725332533110), powerIntervalFromScaled (1662270561621804101/1000000000000000000:ℚ) (20942121479269,20964222092882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802)⟩,⟨powerIntervalFromScaled (184248553958558843/100000000000000000:ℚ) (24324409712012,24355282387640), powerIntervalFromScaled (1914435272836204101/1000000000000000000:ℚ) (25718225495980,25752914704033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (289563998759/164463820800:ℚ) (34516478099416,34712286196716), powerIntervalFromScaled (726968379173/411159552000:ℚ) (34836639092957,35035740471938)⟩,⟨powerIntervalFromScaled (204762463769806523/125000000000000000:ℚ) (20500655977692,20521666798021), powerIntervalFromScaled (68250167057815907/40000000000000000:ℚ) (21752949367396,21777086057063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (201528406281856523/125000000000000000:ℚ) (20031382315285,20051249614109), powerIntervalFromScaled (67238193723715907/40000000000000000:ℚ) (21285385621826,21308342825509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802), powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827)⟩,⟨powerIntervalFromScaled (232724728113244023/125000000000000000:ℚ) (24696142246073,24728021883779), powerIntervalFromScaled (77376810581371907/40000000000000000:ℚ) (26109659718427,26145440447828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (726968379173/411159552000:ℚ) (34836639092957,35035740471938), powerIntervalFromScaled (1460053522897/822319104000:ℚ) (35158406952721,35360831818554)⟩,⟨powerIntervalFromScaled (1655304079067936613/1000000000000000000:ℚ) (20814581706461,20836366097896), powerIntervalFromScaled (1724090607352631581/1000000000000000000:ℚ) (22084491176842,22109472951073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494)⟩,⟨powerIntervalFromScaled (1630262448470136613/1000000000000000000:ℚ) (20358145705740,20378807617464), powerIntervalFromScaled (1699639410746631581/1000000000000000000:ℚ) (21630393785846,21654219911227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459)⟩,⟨powerIntervalFromScaled (1881109598293936613/1000000000000000000:ℚ) (25069621725185,25102521119830), powerIntervalFromScaled (1954406655943131581/1000000000000000000:ℚ) (26502964082889,26539850006189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460053522897/822319104000:ℚ) (35158406952721,35360831818554), powerIntervalFromScaled (183271285931/102789888000:ℚ) (35481782960953,35687561611698)⟩,⟨powerIntervalFromScaled (1672497015320241411/1000000000000000000:ℚ) (21129783957101,21152351879471), powerIntervalFromScaled (348383448468680509/200000000000000000:ℚ) (22417412370631,22443249910447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1648295915181541411/1000000000000000000:ℚ) (20686524790246,20707992802021), powerIntervalFromScaled (343664814689120509/200000000000000000:ℚ) (21977132042390,22001839378467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547)⟩,⟨powerIntervalFromScaled (1900420678379841411/1000000000000000000:ℚ) (25444834617061,25478766518452), powerIntervalFromScaled (394878850425660509/200000000000000000:ℚ) (26898124809276,26936129554264)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (183271285931/102789888000:ℚ) (35481782960953,35687561611698), powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35806768395559,36015931221903)⟩,⟨powerIntervalFromScaled (422419582718842983/250000000000000000:ℚ) (21446247960266,21469609316838), powerIntervalFromScaled (879866939661320529/500000000000000000:ℚ) (22751697847377,22778401776602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701)⟩,⟨powerIntervalFromScaled (416581868658242983/250000000000000000:ℚ) (21016506017987,21038791574083), powerIntervalFromScaled (868504321101220529/500000000000000000:ℚ) (22325586607779,22351187400861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547), powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017)⟩,⟨powerIntervalFromScaled (479932721455742983/250000000000000000:ℚ) (25821767520810,25856744633674), powerIntervalFromScaled (997191430167020529/500000000000000000:ℚ) (27295128247281,27334265396928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35806768395559,36015931221903), powerIntervalFromScaled (29568076331/16446382080:ℚ) (36133364530130,36345942015138)⟩,⟨powerIntervalFromScaled (1706847839713174201/1000000000000000000:ℚ) (21763959086430,21788123723921), powerIntervalFromScaled (355508063672512233/200000000000000000:ℚ) (23087332643795,23114913529037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1684356953030174201/1000000000000000000:ℚ) (21348075981933,21371190483704), powerIntervalFromScaled (351138586027332233/200000000000000000:ℚ) (22675743839979,22702250293627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916)⟩,⟨powerIntervalFromScaled (1939040043272174201/1000000000000000000:ℚ) (26200407163944,26236442147897), powerIntervalFromScaled (402874457988072233/200000000000000000:ℚ) (27693960873446,27734243965846)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (29568076331/16446382080:ℚ) (36133364530130,36345942015138), powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36461572633981,36677595352836)⟩,⟨powerIntervalFromScaled (344801071558779523/200000000000000000:ℚ) (22082902842711,22107880551293), powerIntervalFromScaled (448834090415172793/250000000000000000:ℚ) (23424301931597,23452770282233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (340476835700519523/200000000000000000:ℚ) (21681221415275,21705176221133), powerIntervalFromScaled (443594188108372793/250000000000000000:ℚ) (23027590235136,23055014510107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445)⟩,⟨powerIntervalFromScaled (391669595065399523/200000000000000000:ℚ) (26580740399469,26617845868992), powerIntervalFromScaled (508590588105397793/250000000000000000:ℚ) (28094609288325,28136051816642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36461572633981,36677595352836), powerIntervalFromScaled (372659336413/205579776000:ℚ) (36791393972178,37010892591933)⟩,⟨powerIntervalFromScaled (1741150703020595951/1000000000000000000:ℚ) (22403064869805,22428865383125), powerIntervalFromScaled (226640226687474217/125000000000000000:ℚ) (23762591014517,23791957282680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1720408981066195951/1000000000000000000:ℚ) (22015929187995,22040735613386), powerIntervalFromScaled (224132490788061717/125000000000000000:ℚ) (23381112424246,23409466638442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445), powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992)⟩,⟨powerIntervalFromScaled (1977654508500495951/1000000000000000000:ℚ) (26962754203093,27000942727506), powerIntervalFromScaled (256794107663211717/125000000000000000:ℚ) (28497060213740,28539675626155)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (372659336413/205579776000:ℚ) (36791393972178,37010892591933), powerIntervalFromScaled (1496754110203/822319104000:ℚ) (37122829805573,37345835084899)⟩,⟨powerIntervalFromScaled (1758283695202019909/1000000000000000000:ℚ) (22724430939025,22751063934224), powerIntervalFromScaled (457724120052000219/250000000000000000:ℚ) (24102185325415,24132459905986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1738431192586619909/1000000000000000000:ℚ) (22352186303547,22377855620924), powerIntervalFromScaled (452935567736950219/250000000000000000:ℚ) (23736297169916,23765593398337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174)⟩,⟨powerIntervalFromScaled (1996959471182219909/1000000000000000000:ℚ) (27346435670504,27385719773943), powerIntervalFromScaled (518585908033875219/250000000000000000:ℚ) (28901300490142,28945102189806)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (1496754110203/822319104000:ℚ) (37122829805573,37345835084899), powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37289153550841,37513923723017)⟩,⟨powerIntervalFromScaled (111464842739188959/62500000000000000:ℚ) (23198826785474,23226700535403), powerIntervalFromScaled (366362024888952781/200000000000000000:ℚ) (24119681628585,24150003192765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (59856406439/32892764160:ℚ) (37104150114703,37326957394788)⟩,⟨powerIntervalFromScaled (110280248409663959/62500000000000000:ℚ) (22841082436949,22868019224970), powerIntervalFromScaled (362622698324372781/200000000000000000:ℚ) (23762432373679,23791798219140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174), powerIntervalFromScaled (514497024197/274106368000:ℚ) (39708693228015,39959517218149)⟩,⟨powerIntervalFromScaled (126518501338295209/62500000000000000:ℚ) (27892631283994,27933488279076), powerIntervalFromScaled (415273894791592781/200000000000000000:ℚ) (28942364927878,28986287590278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37289153550841,37513923723017), powerIntervalFromScaled (751435437377/411159552000:ℚ) (37455881390835,37682424179771)⟩,⟨powerIntervalFromScaled (56001141579503893/31250000000000000:ℚ) (23361704238861,23390007200416), powerIntervalFromScaled (1840646595101041707/1000000000000000000:ℚ) (24289104762456,24319882223515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (37104150114703,37326957394788), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (55423005841572643/31250000000000000:ℚ) (23011724699118,23039107421008), powerIntervalFromScaled (1822410032491341707/1000000000000000000:ℚ) (23939859455659,23969699003406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (39708693228015,39959517218149), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869)⟩,⟨powerIntervalFromScaled (63562203070672643/31250000000000000:ℚ) (28087140045375,28128560883299), powerIntervalFromScaled (2086320907410841707/1000000000000000000:ℚ) (29144347876547,29188866727791)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (751435437377/411159552000:ℚ) (37455881390835,37682424179771), powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37623013481988,37851336622980)⟩,⟨powerIntervalFromScaled (1800632415939721367/1000000000000000000:ℚ) (23524877261631,23553611842804), powerIntervalFromScaled (1849480233819843821/1000000000000000000:ℚ) (24458843533755,24490079436636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (500903611779/274106368000:ℚ) (37447146813175,37673596652699)⟩,⟨powerIntervalFromScaled (1782587685961221367/1000000000000000000:ℚ) (23182749821916,23210581294660), powerIntervalFromScaled (1831706236791743821/1000000000000000000:ℚ) (24117691978290,24148008198658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869), powerIntervalFromScaled (91164220409/48371712000:ℚ) (40064542801509,40319257037582)⟩,⟨powerIntervalFromScaled (2043684514758921367/1000000000000000000:ℚ) (28282061395823,28324049206432), powerIntervalFromScaled (2096272275280043821/1000000000000000000:ℚ) (29346767887897,29391886227945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37623013481988,37851336622980), powerIntervalFromScaled (301797527861/164463820800:ℚ) (37790549980477,38020661220188)⟩,⟨powerIntervalFromScaled (1809225118096691811/1000000000000000000:ℚ) (23688344118399,23717512720102), powerIntervalFromScaled (1858311017218376691/1000000000000000000:ℚ) (24628896171781,24660593054289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (37447146813175,37673596652699), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1791638451215391811/1000000000000000000:ℚ) (23354156225512,23382439260695), powerIntervalFromScaled (1841002082729176691/1000000000000000000:ℚ) (24295928337092,24326724195055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (40064542801509,40319257037582), powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247)⟩,⟨powerIntervalFromScaled (2053378050048791811/1000000000000000000:ℚ) (28477393762048,28519951669513), powerIntervalFromScaled (2106223555324276691/1000000000000000000:ℚ) (29549623363005,29595344486191)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (301797527861/164463820800:ℚ) (37790549980477,38020661220188), powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37958491042224,38190398138667)⟩,⟨powerIntervalFromScaled (908907307604946091/500000000000000000:ℚ) (23852103081301,23881708097369), powerIntervalFromScaled (116696182626986279/62500000000000000:ℚ) (24799260913274,24831421306081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37791859178438,38021984404592)⟩,⟨powerIntervalFromScaled (900344231184596091/500000000000000000:ℚ) (23525942337689,23554679741496), powerIntervalFromScaled (115643596789017529/62500000000000000:ℚ) (24474566935118,24505845390285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532)⟩,⟨powerIntervalFromScaled (1031535541692596091/500000000000000000:ℚ) (28673135577676,28716266700496), powerIntervalFromScaled (132260920338642529/62500000000000000:ℚ) (29752912709779,29799239904802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37958491042224,38190398138667), powerIntervalFromScaled (94694025241/51394944000:ℚ) (38126836822893,38360547545418)⟩,⟨powerIntervalFromScaled (1826400885584790937/1000000000000000000:ℚ) (24016152429915,24046196247103), powerIntervalFromScaled (187596392511322899/100000000000000000:ℚ) (24969936002360,25002562429003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37791859178438,38021984404592), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1809737699206190937/1000000000000000000:ℚ) (23698106593762,23727301166977), powerIntervalFromScaled (185959261291232899/100000000000000000:ℚ) (24653606182895,24685370189506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814)⟩,⟨powerIntervalFromScaled (2072763594130790937/1000000000000000000:ℚ) (28869285283162,28912992734160), powerIntervalFromScaled (212612576355282899/100000000000000000:ℚ) (29956634342908,30003570892834)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (94694025241/51394944000:ℚ) (38126836822893,38360547545418), powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38295587477895,38531109607174)⟩,⟨powerIntervalFromScaled (1834983907636379333/1000000000000000000:ℚ) (24180490451173,24210975449165), powerIntervalFromScaled (1884786003431861673/1000000000000000000:ℚ) (25140919690459,25174014667338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (38138288574958,38372122114261)⟩,⟨powerIntervalFromScaled (1818786141616279333/1000000000000000000:ℚ) (23870647436492,23900301974496), powerIntervalFromScaled (1868887254140561673/1000000000000000000:ℚ) (24833044498302,24865297005228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181)⟩,⟨powerIntervalFromScaled (2082455561756279333/1000000000000000000:ℚ) (29065841325726,29110128212052), powerIntervalFromScaled (2136076647832561673/1000000000000000000:ℚ) (30160786683769,30208335866026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38295587477895,38531109607174), powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38464743162384,38702084490396)⟩,⟨powerIntervalFromScaled (230445457486053871/125000000000000000:ℚ) (24345115439299,24376043990701), powerIntervalFromScaled (473401283518011291/250000000000000000:ℚ) (25312210236210,25345776272593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (38138288574958,38372122114261), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (228479221199341371/125000000000000000:ℚ) (24043563315999,24073680608772), powerIntervalFromScaled (469545362742136291/250000000000000000:ℚ) (25012880306517,25045624257256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436)⟩,⟨powerIntervalFromScaled (261518370729891371/125000000000000000:ℚ) (29262802159281,29307671582408), powerIntervalFromScaled (536506839119011291/250000000000000000:ℚ) (30365368160377,30413533246756)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38464743162384,38702084490396), powerIntervalFromScaled (609711820273/328927641600:ℚ) (38634304031263,38873472361279)⟩,⟨powerIntervalFromScaled (1852140120971974091/1000000000000000000:ℚ) (24510025695716,24541400166064), powerIntervalFromScaled (951210647116366451/500000000000000000:ℚ) (25483805905412,25517845503431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617)⟩,⟨powerIntervalFromScaled (1836880563241074091/1000000000000000000:ℚ) (24216852689680,24247435521798), powerIntervalFromScaled (943737591083266451/500000000000000000:ℚ) (25193112039925,25226350372599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092)⟩,⟨powerIntervalFromScaled (2101837786062674091/1000000000000000000:ℚ) (29460166244360,29505621300086), powerIntervalFromScaled (1077988933907016451/500000000000000000:ℚ) (30570377207310,30619161463959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (609711820273/328927641600:ℚ) (38634304031263,38873472361279), powerIntervalFromScaled (763668966479/411159552000:ℚ) (38804270239185,39045273385749)⟩,⟨powerIntervalFromScaled (1860713269625102219/1000000000000000000:ℚ) (24675219528991,24707042276750), powerIntervalFromScaled (955617230612905943/500000000000000000:ℚ) (25655704970931,25690220625585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1845926502758302219/1000000000000000000:ℚ) (24390514022130,24421565172764), powerIntervalFromScaled (948384213307305943/500000000000000000:ℚ) (25373738138037,25407473785393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378)⟩,⟨powerIntervalFromScaled (2111528002215302219/1000000000000000000:ℚ) (29657932048056,29703975826500), powerIntervalFromScaled (1082964080144355943/500000000000000000:ℚ) (30775812265639,30825218953064)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (763668966479/411159552000:ℚ) (38804270239185,39045273385749), powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38974641940549,39217487729470)⟩,⟨powerIntervalFromScaled (1869283084691495371/1000000000000000000:ℚ) (24840695254750,24872968631318), powerIntervalFromScaled (1920044612475449447/1000000000000000000:ℚ) (25827905712645,25862899911797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727)⟩,⟨powerIntervalFromScaled (1854971568451795371/1000000000000000000:ℚ) (24564545785057,24596068027973), powerIntervalFromScaled (1906061163301149447/1000000000000000000:ℚ) (25554757047401,25588992936806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240)⟩,⟨powerIntervalFromScaled (2121217594189295371/1000000000000000000:ℚ) (29856098043947,29902733629552), powerIntervalFromScaled (2175878212452449447/1000000000000000000:ℚ) (30981671782862,31031704155922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38974641940549,39217487729470), powerIntervalFromScaled (1533454697509/822319104000:ℚ) (39145419289504,39390115557835)⟩,⟨powerIntervalFromScaled (1877849545119681761/1000000000000000000:ℚ) (25006451195614,25039177545322), powerIntervalFromScaled (1928851725516854941/1000000000000000000:ℚ) (26000406417358,26035881641740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1864015740728481761/1000000000000000000:ℚ) (24738946457206,24770942560767), powerIntervalFromScaled (1915353371322754941/1000000000000000000:ℚ) (25736167221547,25770906274986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339)⟩,⟨powerIntervalFromScaled (2130906541980081761/1000000000000000000:ℚ) (30054662712035,30101893183565), powerIntervalFromScaled (2185828002967254941/1000000000000000000:ℚ) (31187954212845,31238615520753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (1533454697509/822319104000:ℚ) (39145419289504,39390115557835), powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39316602439950,39563157035977)⟩,⟨powerIntervalFromScaled (75456505198460829/40000000000000000:ℚ) (25172485681113,25205667341229), powerIntervalFromScaled (968827888997844107/500000000000000000:ℚ) (26173205378749,26209164101959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847)⟩,⟨powerIntervalFromScaled (74922360003828829/40000000000000000:ℚ) (24913714524279,24946187251438), powerIntervalFromScaled (962322514941344107/500000000000000000:ℚ) (25917967120891,25953212254967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052)⟩,⟨powerIntervalFromScaled (85623793027392829/40000000000000000:ℚ) (30253624538672,30301452969213), powerIntervalFromScaled (1097888755301594107/500000000000000000:ℚ) (31394658015750,31445951502067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39316602439950,39563157035977), powerIntervalFromScaled (4528151359/2418585600:ℚ) (39488191545540,39736612328765)⟩,⟨powerIntervalFromScaled (189497231837241549/100000000000000000:ℚ) (25338797047644,25372436348370), powerIntervalFromScaled (1946456747666644681/1000000000000000000:ℚ) (26346300897287,26382745585791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (188210132716071549/100000000000000000:ℚ) (25088848478862,25121800587169), powerIntervalFromScaled (1933936118290044681/1000000000000000000:ℚ) (26100155212670,26135909338601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052), powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477)⟩,⟨powerIntervalFromScaled (215028242550231549/100000000000000000:ℚ) (30452982016511,30501411473467), powerIntervalFromScaled (2205726714237844681/1000000000000000000:ℚ) (31601781657974,31653710560611)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (4528151359/2418585600:ℚ) (39488191545540,39736612328765), powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39660186759677,39910481600804)⟩,⟨powerIntervalFromScaled (1903528589609596101/1000000000000000000:ℚ) (25505383638382,25539482902862), powerIntervalFromScaled (1955254612392665943/1000000000000000000:ℚ) (26519691280172,26556624393305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464)⟩,⟨powerIntervalFromScaled (1891142702629696101/1000000000000000000:ℚ) (25264346820355,25297781061950), powerIntervalFromScaled (1943226615958665943/1000000000000000000:ℚ) (26282729970860,26318995994478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477), powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432)⟩,⟨powerIntervalFromScaled (2159969321731496101/1000000000000000000:ℚ) (30652733644432,30701767189529), powerIntervalFromScaled (2215675592855465943/1000000000000000000:ℚ) (31809323612094,31861891163308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39660186759677,39910481600804), powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39832588235520,40084765016440)⟩,⟨powerIntervalFromScaled (1912081423030917269/1000000000000000000:ℚ) (25672243803208,25706805347528), powerIntervalFromScaled (61376542192006229/31250000000000000:ℚ) (26693374841272,26730798831236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1900183107306117269/1000000000000000000:ℚ) (25440208054876,25474127176494), powerIntervalFromScaled (61016140700199979/31250000000000000:ℚ) (26465689876110,26502470697857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452)⟩,⟨powerIntervalFromScaled (2169655494770417269/1000000000000000000:ℚ) (30852877927475,30902518616759), powerIntervalFromScaled (69550753923293729/31250000000000000:ℚ) (32017282356792,32070491783185)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39832588235520,40084765016440), powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (40005396125980,40259462739756)⟩,⟨powerIntervalFromScaled (1920630798095232833/1000000000000000000:ℚ) (25839375898671,25874402031860), powerIntervalFromScaled (1972840938997895739/1000000000000000000:ℚ) (26867349901049,26905267212918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322)⟩,⟨powerIntervalFromScaled (1909222522091132833/1000000000000000000:ℚ) (25616430695219,25650837438186), powerIntervalFromScaled (1961805757254495739/1000000000000000000:ℚ) (26649033415677,26686331930604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798)⟩,⟨powerIntervalFromScaled (2179340925116132833/1000000000000000000:ℚ) (31053413376798,31103664260634), powerIntervalFromScaled (2235572291502095739/1000000000000000000:ℚ) (32225656376814,32279510899330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (40005396125980,40259462739756), powerIntervalFromScaled (775902495581/411159552000:ℚ) (40178610583725,40434574934577)⟩,⟨powerIntervalFromScaled (1929176694360078687/1000000000000000000:ℚ) (26006778287893,26042271311925), powerIntervalFromScaled (1981629357135643657/1000000000000000000:ℚ) (27041614786497,27080027858214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1918260927981778687/1000000000000000000:ℚ) (25793013260761,25827910360994), powerIntervalFromScaled (1971094360225543657/1000000000000000000:ℚ) (26832759083330,26870578181099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450)⟩,⟨powerIntervalFromScaled (2189025593362978687/1000000000000000000:ℚ) (31254338509598,31305202632668), powerIntervalFromScaled (2245520070022943657/1000000000000000000:ℚ) (32434444162882,32488946996806)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (775902495581/411159552000:ℚ) (40178610583725,40434574934577), powerIntervalFromScaled (24877813975/13157105664:ℚ) (40352231761177,40610101764471)⟩,⟨powerIntervalFromScaled (242214886435215213/125000000000000000:ℚ) (26174449340521,26210411550320), powerIntervalFromScaled (995207291422165417/500000000000000000:ℚ) (27216167831090,27255079093470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466)⟩,⟨powerIntervalFromScaled (240912288258790213/125000000000000000:ℚ) (25969954277397,26005344465407), powerIntervalFromScaled (990191145571915417/500000000000000000:ℚ) (27016865379310,27055207944186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114)⟩,⟨powerIntervalFromScaled (274838685025265213/125000000000000000:ℚ) (31455651849056,31507132250364), powerIntervalFromScaled (1127733720254315417/500000000000000000:ℚ) (32643644211666,32698798566622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (24877813975/13157105664:ℚ) (40352231761177,40610101764471), powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40526259810516,40786043392744)⟩,⟨powerIntervalFromScaled (1946257969214070353/1000000000000000000:ℚ) (26342387432661,26378821116101), powerIntervalFromScaled (399839318902798213/200000000000000000:ℚ) (27391007374701,27430419251433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1936334637543870353/1000000000000000000:ℚ) (26147252277480,26183138278367), powerIntervalFromScaled (397933905986778213/200000000000000000:ℚ) (27201350810246,27240219721100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114), powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219)⟩,⟨powerIntervalFromScaled (2208392566420870353/1000000000000000000:ℚ) (31657351924289,31709451637155), powerIntervalFromScaled (453082876492298213/200000000000000000:ℚ) (32853255025709,32909064105659)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40526259810516,40786043392744), powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40700694883680,40962399982450)⟩,⟨powerIntervalFromScaled (977396653703804351/500000000000000000:ℚ) (26510590946812,26547498384720), powerIntervalFromScaled (1003987685318838249/500000000000000000:ℚ) (27566131763560,27606046671203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269)⟩,⟨powerIntervalFromScaled (972684951841354351/500000000000000000:ℚ) (26324905799736,26361290333192), powerIntervalFromScaled (999478028309788249/500000000000000000:ℚ) (27386213889092,27425612019399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920)⟩,⟨powerIntervalFromScaled (1109037416450654351/500000000000000000:ℚ) (31859437270276,31912159322339), powerIntervalFromScaled (1137680437742338249/500000000000000000:ℚ) (33063275113369,33119742116611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40700694883680,40962399982450), powerIntervalFromScaled (195504815033/102789888000:ℚ) (40875537132365,41139171696383)⟩,⟨powerIntervalFromScaled (1963325086009058111/1000000000000000000:ℚ) (26679058271814,26716441737972), powerIntervalFromScaled (1008375444905103279/500000000000000000:ℚ) (27741539350182,27781959698171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1954404085860358111/1000000000000000000:ℚ) (26502913389212,26539799169520), powerIntervalFromScaled (1004120925661803279/500000000000000000:ℚ) (27571453135066,27611383352901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098)⟩,⟨powerIntervalFromScaled (2227756260620158111/1000000000000000000:ℚ) (32061906427817,32115253841035), powerIntervalFromScaled (1142653449640853279/500000000000000000:ℚ) (33273702988776,33330831107943)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (195504815033/102789888000:ℚ) (40875537132365,41139171696383), powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (41050786708027,41316358697084)⟩,⟨powerIntervalFromScaled (394370657011982247/200000000000000000:ℚ) (26847787802777,26885649563924), powerIntervalFromScaled (506380782681794103/250000000000000000:ℚ) (27917228493305,27958156683950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472)⟩,⟨powerIntervalFromScaled (392687433108422247/200000000000000000:ℚ) (26681273597203,26718663333238), powerIntervalFromScaled (504381723566494103/250000000000000000:ℚ) (27757067073569,27797532241610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363)⟩,⟨powerIntervalFromScaled (447487366129462247/200000000000000000:ℚ) (32264757943465,32318733734112), powerIntervalFromScaled (573813108413769103/250000000000000000:ℚ) (33484537171763,33542329593821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (41050786708027,41316358697084), powerIntervalFromScaled (314031056963/164463820800:ℚ) (41226443761882,41493961146841)⟩,⟨powerIntervalFromScaled (1980377884696293717/1000000000000000000:ℚ) (27016777941030,27055120256866), powerIntervalFromScaled (2034292072184505893/1000000000000000000:ℚ) (28093197557843,28134635986331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1972469124284693717/1000000000000000000:ℚ) (26859984981192,26897881376418), powerIntervalFromScaled (2026811165763805893/1000000000000000000:ℚ) (27943054236141,27984057211663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051)⟩,⟨powerIntervalFromScaled (2247116524145393717/1000000000000000000:ℚ) (32467990369477,32522597548147), powerIntervalFromScaled (2305197458505505893/1000000000000000000:ℚ) (33695776187817,33754236094062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (314031056963/164463820800:ℚ) (41226443761882,41493961146841), powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41402508444907,41671979207687)⟩,⟨powerIntervalFromScaled (1988898865147723729/1000000000000000000:ℚ) (27186027094060,27224852217248), powerIntervalFromScaled (2043057693077450117/1000000000000000000:ℚ) (28269444914826,28311395969221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214)⟩,⟨powerIntervalFromScaled (1981499943735123729/1000000000000000000:ℚ) (27039046104779,27077451857252), powerIntervalFromScaled (2036094646230150117/1000000000000000000:ℚ) (28129413160386,28170956795261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051), powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229)⟩,⟨powerIntervalFromScaled (2256795322368923729/1000000000000000000:ℚ) (32671602263760,32726843835362), powerIntervalFromScaled (2315141953831650117/1000000000000000000:ℚ) (33907418568030,33966549134090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41402508444907,41671979207687), powerIntervalFromScaled (788136024683/411159552000:ℚ) (41578980907840,41850413041403)⟩,⟨powerIntervalFromScaled (99870810336815491/50000000000000000:ℚ) (27355533675452,27394843851619), powerIntervalFromScaled (2051819972399320717/1000000000000000000:ℚ) (28445968941330,28488435002575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (99526480281505491/50000000000000000:ℚ) (27218455537623,27257373339990), powerIntervalFromScaled (2045377316173320717/1000000000000000000:ℚ) (28316142389913,28358229530611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229), powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694)⟩,⟨powerIntervalFromScaled (113323660333180491/50000000000000000:ℚ) (32875592189816,32931471153580), powerIntervalFromScaled (2325085899728420717/1000000000000000000:ℚ) (34119462849039,34179267244870)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (788136024683/411159552000:ℚ) (41578980907840,41850413041403), powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41755861301185,42029262809520)⟩,⟨powerIntervalFromScaled (1002964944938037151/500000000000000000:ℚ) (27525296104833,27565093572574), powerIntervalFromScaled (2060578889241234767/1000000000000000000:ℚ) (28622768020436,28665751462354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974)⟩,⟨powerIntervalFromScaled (1138075079232537151/500000000000000000:ℚ) (33079958716684,33136478066156), powerIntervalFromScaled (2335029276386634767/1000000000000000000:ℚ) (34331907572974,34392388962858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41755861301185,42029262809520), powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41933149775206,42208528673316)⟩,⟨powerIntervalFromScaled (50360997376808139/25000000000000000:ℚ) (27695312807821,27735599798701), powerIntervalFromScaled (258666802848892271/125000000000000000:ℚ) (28799840541174,28843343730469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330)⟩,⟨powerIntervalFromScaled (57145653982468139/25000000000000000:ℚ) (33284700418898,33341863141943), powerIntervalFromScaled (293121508011567271/125000000000000000:ℚ) (34544751287420,34605912829968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41933149775206,42208528673316), powerIntervalFromScaled (634178878477/328927641600:ℚ) (42110846479933,42388210793821)⟩,⟨powerIntervalFromScaled (1011473101460416257/500000000000000000:ℚ) (27865582215967,27906360954526), powerIntervalFromScaled (1039043276166363441/500000000000000000:ℚ) (28977184898456,29021210194716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755)⟩,⟨powerIntervalFromScaled (1147750595389416257/500000000000000000:ℚ) (33489815876434,33547624955232), powerIntervalFromScaled (1177457121613063441/500000000000000000:ℚ) (34757992545345,34819837393491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (634178878477/328927641600:ℚ) (42110846479933,42388210793821), powerIntervalFromScaled (397126394617/205579776000:ℚ) (42288951565162,42568309331817)⟩,⟨powerIntervalFromScaled (507862198526683271/250000000000000000:ℚ) (28036102766698,28077375470449), powerIntervalFromScaled (16694682057960869/8000000000000000:ℚ) (29154799493042,29199349248738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755), powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976)⟩,⟨powerIntervalFromScaled (576293808651883271/250000000000000000:ℚ) (33695303674651,33753762085705), powerIntervalFromScaled (18918846354088069/8000000000000000:ℚ) (34971629905067,35034161206069)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (397126394617/205579776000:ℚ) (42288951565162,42568309331817), powerIntervalFromScaled (187242818911/96743424000:ℚ) (42467465180455,42748824447836)⟩,⟨powerIntervalFromScaled (2039947649404195883/1000000000000000000:ℚ) (28206872903267,28248641782703), powerIntervalFromScaled (2095580517001475177/1000000000000000000:ℚ) (29332682731467,29377759291955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976), powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455)⟩,⟨powerIntervalFromScaled (2314848272574095883/1000000000000000000:ℚ) (33901162404248,33960273118375), powerIntervalFromScaled (2374796697763375177/1000000000000000000:ℚ) (35185661930195,35248882825635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (187242818911/96743424000:ℚ) (42467465180455,42748824447836), powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42646387475139,42929756302164)⟩,⟨powerIntervalFromScaled (1024221374837815417/500000000000000000:ℚ) (28377891074703,28420158333296), powerIntervalFromScaled (263040288896103221/125000000000000000:ℚ) (29510833026006,29556438729531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391)⟩,⟨powerIntervalFromScaled (1162260143277265417/500000000000000000:ℚ) (34107390661214,34167156643552), powerIntervalFromScaled (298092116798940721/125000000000000000:ℚ) (35400087189594,35464000815373)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42646387475139,42929756302164), powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42825718598312,43111105054841)⟩,⟨powerIntervalFromScaled (1028467037935343509/500000000000000000:ℚ) (28549155735751,28591923569960), powerIntervalFromScaled (2113060619406726619/1000000000000000000:ℚ) (29689248794609,29735385972303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720)⟩,⟨powerIntervalFromScaled (1167095629255393509/500000000000000000:ℚ) (34313987046784,34374411256789), powerIntervalFromScaled (2394676484894626619/1000000000000000000:ℚ) (35614904257318,35679513743661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42825718598312,43111105054841), powerIntervalFromScaled (160073910757/82231910400:ℚ) (43005458698837,43292870865661)⟩,⟨powerIntervalFromScaled (1032710804512975261/500000000000000000:ℚ) (28720665346831,28763935946099), powerIntervalFromScaled (424359084293394527/200000000000000000:ℚ) (29867928460864,29914599436749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113)⟩,⟨powerIntervalFromScaled (1171930585244775261/500000000000000000:ℚ) (34520950167380,34582035558827), powerIntervalFromScaled (480923066022434527/200000000000000000:ℚ) (35830111712577,35895420184025)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (160073910757/82231910400:ℚ) (43005458698837,43292870865661), powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (43185607925348,43475053894175)⟩,⟨powerIntervalFromScaled (1036952665131890297/500000000000000000:ℚ) (28892418373978,28936193920741), powerIntervalFromScaled (426105339438551943/200000000000000000:ℚ) (30046870453939,30094077544930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983)⟩,⟨powerIntervalFromScaled (1176765002311190297/500000000000000000:ℚ) (34728278634579,34790028155563), powerIntervalFromScaled (482910690194711943/200000000000000000:ℚ) (36045708139690,36111718715105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (43185607925348,43475053894175), powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43366166426251,43657654299687)⟩,⟨powerIntervalFromScaled (32537269074869831/15625000000000000:ℚ) (29064413288796,29108695958479), powerIntervalFromScaled (2139254426517495369/1000000000000000000:ℚ) (30226073208532,30273818724437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983), powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479)⟩,⟨powerIntervalFromScaled (36924964736313581/15625000000000000:ℚ) (34935971065050,34998387657984), powerIntervalFromScaled (2424490828496695369/1000000000000000000:ℚ) (36261692128030,36328407920591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43366166426251,43657654299687), powerIntervalFromScaled (3219828508793/1644638208000:ℚ) (43547134349720,43840672241262)⟩,⟨powerIntervalFromScaled (130678828868896309/62500000000000000:ℚ) (29236648568420,29281440529446), powerIntervalFromScaled (2147978589464583797/1000000000000000000:ℚ) (30405535164826,30453821408349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479), powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494)⟩,⟨powerIntervalFromScaled (148304023018290059/62500000000000000:ℚ) (35144026080520,35207112682139), powerIntervalFromScaled (2434427443787783797/1000000000000000000:ℚ) (36478062271988,36545486389191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3219828508793/1644638208000:ℚ) (43547134349720,43840672241262), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049666717485887231/500000000000000000:ℚ) (29409122695446,29454426109235), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1191264931254287231/500000000000000000:ℚ) (35352442307730,35416201849088), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T2Pack4Fast.wy smallRowParametersB9T2Pack4Fast.wz smallRowParametersB9T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)]⟩,(5242626273129/8000000000000:ℚ),(3675962273129/8000000000000:ℚ),(279797/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (334220379/1713164800:ℚ) (274482288976,279005001702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369), powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668)⟩,⟨powerIntervalFromScaled (117013027623590771/250000000000000000:ℚ) (3309356986514,3314575674033), powerIntervalFromScaled (356209790039947427/500000000000000000:ℚ) (6102277336994,6106573598563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (334220379/1713164800:ℚ) (274482288976,279005001702), powerIntervalFromScaled (16511195543/51394944000:ℚ) (822409033322,831800717649)⟩,⟨powerIntervalFromScaled (110981434349065771/250000000000000000:ℚ) (3063831034476,3068999629610), powerIntervalFromScaled (349629474798297427/500000000000000000:ℚ) (5938769866676,5943181011740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558)⟩,⟨powerIntervalFromScaled (109429337351340771/250000000000000000:ℚ) (3001617130419,3006768664631), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668), powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791)⟩,⟨powerIntervalFromScaled (315437186165279513/500000000000000000:ℚ) (5112020716440,5116910651926), powerIntervalFromScaled (187842691642610317/250000000000000000:ℚ) (6594270484112,6598184081942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16511195543/51394944000:ℚ) (822409033322,831800717649), powerIntervalFromScaled (13168991753/34263296000:ℚ) (1220088834179,1231811399253)⟩,⟨powerIntervalFromScaled (300818484442179513/500000000000000000:ℚ) (4770611150528,4775644839107), powerIntervalFromScaled (181856385381960317/250000000000000000:ℚ) (6290400440594,6294556815005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558), powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725)⟩,⟨powerIntervalFromScaled (296337801668579513/500000000000000000:ℚ) (4667459345563,4672529730795), powerIntervalFromScaled (180314549178360317/250000000000000000:ℚ) (6212866514808,6217081527273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (670068057961794803/1000000000000000000:ℚ) (5581117428178,5585757266583), powerIntervalFromScaled (789327545826696209/1000000000000000000:ℚ) (7085047486784,7088527247931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13168991753/34263296000:ℚ) (1220088834179,1231811399253), powerIntervalFromScaled (5748944929/12848736000:ℚ) (1704515809244,1718279292070)⟩,⟨powerIntervalFromScaled (636003448045994803/1000000000000000000:ℚ) (5172671944929,5177532881259), powerIntervalFromScaled (760253325401396209/1000000000000000000:ℚ) (6708128924900,6711946370483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (751335264359196209/1000000000000000000:ℚ) (6593816636819,6597730612349)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963)⟩,⟨powerIntervalFromScaled (179359301308941113/250000000000000000:ℚ) (6164981702542,6169232242668), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5748944929/12848736000:ℚ) (1704515809244,1718279292070), powerIntervalFromScaled (32822567679/68526592000:ℚ) (1980110930504,1994740415259)⟩,⟨powerIntervalFromScaled (170270270501541113/250000000000000000:ℚ) (5715232383916,5719790181421), powerIntervalFromScaled (14885936048705247/20000000000000000:ℚ) (6504033251179,6508021067547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698)⟩,⟨powerIntervalFromScaled (166737017415566113/250000000000000000:ℚ) (5543304574101,5547966718730), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077)⟩,⟨powerIntervalFromScaled (722313520245318721/1000000000000000000:ℚ) (6226112323188,6230317415098), powerIntervalFromScaled (195740821221387687/250000000000000000:ℚ) (7001990021246,7005546700965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32822567679/68526592000:ℚ) (1980110930504,1994740415259), powerIntervalFromScaled (10495228721/20557977600:ℚ) (2278375709614,2293745484610)⟩,⟨powerIntervalFromScaled (683754278892018721/1000000000000000000:ℚ) (5747936417006,5752473525030), powerIntervalFromScaled (186681274512962687/250000000000000000:ℚ) (6534965244383,6538927819272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698), powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774)⟩,⟨powerIntervalFromScaled (667611967275618721/1000000000000000000:ℚ) (5551343963569,5556001396334), powerIntervalFromScaled (183157362159712687/250000000000000000:ℚ) (6356056330481,6360161985397)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508)⟩,⟨powerIntervalFromScaled (144465975848678619/200000000000000000:ℚ) (6226317721431,6230522659190), powerIntervalFromScaled (782882408102996449/1000000000000000000:ℚ) (7000936507318,7004494153711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10495228721/20557977600:ℚ) (2278375709614,2293745484610), powerIntervalFromScaled (111436871383/205579776000:ℚ) (2599601319467,2615569494391)⟩,⟨powerIntervalFromScaled (136332106591018619/200000000000000000:ℚ) (5722316450919,5726869789404), powerIntervalFromScaled (744422319871896449/1000000000000000000:ℚ) (6505630983238,6509617500928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767)⟩,⟨powerIntervalFromScaled (132672674263498619/200000000000000000:ℚ) (5499959262796,5504646525288), powerIntervalFromScaled (728312428647296449/1000000000000000000:ℚ) (6301574873936,6305722684664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508), powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913)⟩,⟨powerIntervalFromScaled (717488301426940109/1000000000000000000:ℚ) (6165621275445,6169871344526), powerIntervalFromScaled (97248254554465071/125000000000000000:ℚ) (6937248265015,6940863929434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111436871383/205579776000:ℚ) (2599601319467,2615569494391), powerIntervalFromScaled (9826787963/17131648000:ℚ) (2944064862511,2960473988121)⟩,⟨powerIntervalFromScaled (674806073606140109/1000000000000000000:ℚ) (5638693887779,5643299061324), powerIntervalFromScaled (92174453716002571/125000000000000000:ℚ) (6416376741507,6420434947254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (89890535278665071/125000000000000000:ℚ) (6186109896280,6190344825592)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235)⟩,⟨powerIntervalFromScaled (707794292721078621/1000000000000000000:ℚ) (6044654265877,6048991735099), powerIntervalFromScaled (768280614300862577/1000000000000000000:ℚ) (6811548374534,6815276097624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9826787963/17131648000:ℚ) (2944064862511,2960473988121), powerIntervalFromScaled (7318002337/12092928000:ℚ) (3312030814699,3328708446206)⟩,⟨powerIntervalFromScaled (663200270923978621/1000000000000000000:ℚ) (5497989630387,5502678022721), powerIntervalFromScaled (725655906734162577/1000000000000000000:ℚ) (6268122318751,6272295681920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (801675911/1284873600:ℚ) (3542456629565,3559206268202)⟩,⟨powerIntervalFromScaled (640150488724378621/1000000000000000000:ℚ) (5221874269170,5226710935744), powerIntervalFromScaled (705074200712962577/1000000000000000000:ℚ) (6010846763702,6015208045893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235), powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433)⟩,⟨powerIntervalFromScaled (69325695802461873/100000000000000000:ℚ) (5864664924515,5869126036588), powerIntervalFromScaled (75377688031633903/100000000000000000:ℚ) (6625052170300,6628940047378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318002337/12092928000:ℚ) (3312030814699,3328708446206), powerIntervalFromScaled (65445311951/102789888000:ℚ) (3703752251196,3720511463147)⟩,⟨powerIntervalFromScaled (64685579715321873/100000000000000000:ℚ) (5301737165360,5306533035503), powerIntervalFromScaled (70921796324673903/100000000000000000:ℚ) (6062372473777,6066697355212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3542456629565,3559206268202), powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419)⟩,⟨powerIntervalFromScaled (62120527742601873/100000000000000000:ℚ) (4998295832216,5003237370703), powerIntervalFromScaled (68617538176013903/100000000000000000:ℚ) (5777606751066,5782124859528)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (157878900694844511/250000000000000000:ℚ) (5119590983067,5124477354712), powerIntervalFromScaled (750289720700815623/1000000000000000000:ℚ) (6580455180516,6584380255769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65445311951/102789888000:ℚ) (3703752251196,3720511463147), powerIntervalFromScaled (17982474031/25697472000:ℚ) (4559423030470,4575729031328)⟩,⟨powerIntervalFromScaled (145456786418344511/250000000000000000:ℚ) (4543535969557,4548646140299), powerIntervalFromScaled (703900449415315623/1000000000000000000:ℚ) (5996276804303,6000648265730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (137629829691294511/250000000000000000:ℚ) (4191832026662,4197028429089), powerIntervalFromScaled (678244927171515623/1000000000000000000:ℚ) (5680598740911,5685178158046)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (360736181571512769/500000000000000000:ℚ) (6215553892238,6219766895219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17982474031/25697472000:ℚ) (4559423030470,4575729031328), powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928)⟩,⟨powerIntervalFromScaled (87705332822473787/500000000000000000:ℚ) (792275244961,795142717993), powerIntervalFromScaled (335873848476612769/500000000000000000:ℚ) (5601507235563,5606134894233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928), powerIntervalFromScaled (30951642377/25697472000:ℚ) (15029250427722,15057235882670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (378033588267/1000000000000:ℚ) (2424498335190,2429398433135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (527096249/401523000:ℚ) (18147345214434,18196794720991)⟩,⟨powerIntervalFromScaled (185566675660178621/1000000000000000000:ℚ) (859966863396,862978512031), powerIntervalFromScaled (638575146634015623/1000000000000000000:ℚ) (5203166517798,5208012490376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30951642377/25697472000:ℚ) (15029250427722,15057235882670), powerIntervalFromScaled (22795956309/17131648000:ℚ) (18693408427985,18746883546732)⟩,⟨powerIntervalFromScaled (243616158316778621/1000000000000000000:ℚ) (1278389542089,1282142013317), powerIntervalFromScaled (693584029208115623/1000000000000000000:ℚ) (5868695662710,5873154091101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (817756618110515623/1000000000000000000:ℚ) (7459786215286,7462901930665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (18147345214434,18196794720991), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (109977411243866113/250000000000000000:ℚ) (3023540287031,3028698041009), powerIntervalFromScaled (122619167809277571/125000000000000000:ℚ) (9723773030654,9724161149377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22795956309/17131648000:ℚ) (18693408427985,18746883546732), powerIntervalFromScaled (748724531/513949440:ℚ) (22795527526559,22881456392152)⟩,⟨powerIntervalFromScaled (123628991582641113/250000000000000000:ℚ) (3585391856883,3590635925479), powerIntervalFromScaled (128765175111240071/125000000000000000:ℚ) (10441112564409,10441755708649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (154438347080366113/250000000000000000:ℚ) (4957890531583,4962849521080), powerIntervalFromScaled (147641121479715071/125000000000000000:ℚ) (12739715856370,12744118422405)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642)⟩,⟨powerIntervalFromScaled (783240970124494803/1000000000000000000:ℚ) (7005607571850,7009160930490), powerIntervalFromScaled (1093387394083496209/1000000000000000000:ℚ) (11386719866515,11388830093029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748724531/513949440:ℚ) (22795527526559,22881456392152), powerIntervalFromScaled (52076496791/34263296000:ℚ) (25013222417592,25118157026148)⟩,⟨powerIntervalFromScaled (832004129908894803/1000000000000000000:ℚ) (7649853169420,7652773911028), powerIntervalFromScaled (1138697911434096209/1000000000000000000:ℚ) (12079494552639,12082751426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335)⟩,⟨powerIntervalFromScaled (981738806276794803/1000000000000000000:ℚ) (9735116308790,9735488707096), powerIntervalFromScaled (1304202007452796209/1000000000000000000:ℚ) (14715477131646,14723591247634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642), powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992)⟩,⟨powerIntervalFromScaled (462921184018179513/500000000000000000:ℚ) (8938346071292,8939775639889), powerIntervalFromScaled (315095117264810317/250000000000000000:ℚ) (14001811916325,14008538750014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52076496791/34263296000:ℚ) (25013222417592,25118157026148), powerIntervalFromScaled (81357037273/51394944000:ℚ) (27343219790492,27469098122114)⟩,⟨powerIntervalFromScaled (485380175284429513/500000000000000000:ℚ) (9576947616635,9577537510533), powerIntervalFromScaled (325299064267860317/250000000000000000:ℚ) (14666173142516,14674189797844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335), powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656)⟩,⟨powerIntervalFromScaled (567399918908779513/500000000000000000:ℚ) (12019393878723,12022548979042), powerIntervalFromScaled (370481087606410317/250000000000000000:ℚ) (17720428999266,17734901863051)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992), powerIntervalFromScaled (10309053917/6424368000:ℚ) (28170891944489,28304434458156)⟩,⟨powerIntervalFromScaled (558941825600261281/500000000000000000:ℚ) (11759668015329,11762388266936), powerIntervalFromScaled (650885312154897427/500000000000000000:ℚ) (14675590618543,14683625871390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81357037273/51394944000:ℚ) (27343219790492,27469098122114), powerIntervalFromScaled (22127515551/13705318400:ℚ) (28550605300309,28687701635570)⟩,⟨powerIntervalFromScaled (579164547806411281/500000000000000000:ℚ) (12383588011059,12387366340738), powerIntervalFromScaled (670048671025597427/500000000000000000:ℚ) (15308251685176,15317555823478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101)⟩,⟨powerIntervalFromScaled (668692530447861281/500000000000000000:ℚ) (15263206190278,15272418729107), powerIntervalFromScaled (764356034352147427/500000000000000000:ℚ) (18540015832016,18556355234647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (28170891944489,28304434458156), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635)⟩,⟨powerIntervalFromScaled (1193016139277282697/1000000000000000000:ℚ) (12926637043149,12931372973360), powerIntervalFromScaled (138373765650228327/100000000000000000:ℚ) (16038697824972,16049513386082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22127515551/13705318400:ℚ) (28550605300309,28687701635570), powerIntervalFromScaled (169198658719/102789888000:ℚ) (29786390964897,29935212873615)⟩,⟨powerIntervalFromScaled (1230987474859282697/1000000000000000000:ℚ) (13529383681981,13535220622539), powerIntervalFromScaled (141941274470028327/100000000000000000:ℚ) (16643667027492,16655770495644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101), powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971)⟩,⟨powerIntervalFromScaled (1417820257034782697/1000000000000000000:ℚ) (16616513083508,16628558061446), powerIntervalFromScaled (161609814873588327/100000000000000000:ℚ) (20101376273931,20121413144369)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804)⟩,⟨powerIntervalFromScaled (6342379127592019/5000000000000000:ℚ) (14132814124207,14139791790367), powerIntervalFromScaled (1466097909959569573/1000000000000000000:ℚ) (17445828524007,17459688012494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169198658719/102789888000:ℚ) (29786390964897,29935212873615), powerIntervalFromScaled (20287170683/12092928000:ℚ) (31050681387411,31211743923481)⟩,⟨powerIntervalFromScaled (6519065819095019/5000000000000000:ℚ) (14709095931835,14717197420593), powerIntervalFromScaled (1498957771827269573/1000000000000000000:ℚ) (18017464296228,18032607497171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971), powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047)⟩,⟨powerIntervalFromScaled (7493013506274019/5000000000000000:ℚ) (18011256708478,18026385828333), powerIntervalFromScaled (1703898599383869573/1000000000000000000:ℚ) (21709281426413,21733307344947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804), powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789)⟩,⟨powerIntervalFromScaled (336062866058690771/250000000000000000:ℚ) (15377323600490,15386768563627), powerIntervalFromScaled (1548838451403165429/1000000000000000000:ℚ) (18896115763916,18913282440547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20287170683/12092928000:ℚ) (31050681387411,31211743923481), powerIntervalFromScaled (14640270241/8565824000:ℚ) (32343579559601,32517405166864)⟩,⟨powerIntervalFromScaled (344198486975565771/250000000000000000:ℚ) (15921764555532,15932334905337), powerIntervalFromScaled (1578718474710665429/1000000000000000000:ℚ) (19428675168543,19447096918392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047), powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473)⟩,⟨powerIntervalFromScaled (394930207732140771/250000000000000000:ℚ) (19446620460939,19465084869031), powerIntervalFromScaled (1792100163471565429/1000000000000000000:ℚ) (23362910858442,23391217005735)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327)⟩,⟨powerIntervalFromScaled (177541551646237153/125000000000000000:ℚ) (16659354856708,16671492145682), powerIntervalFromScaled (203993381859509049/125000000000000000:ℚ) (20388751834496,20409488559372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14640270241/8565824000:ℚ) (32343579559601,32517405166864), powerIntervalFromScaled (357851069957/205579776000:ℚ) (33665186916258,33852305337227)⟩,⟨powerIntervalFromScaled (181239779601837153/125000000000000000:ℚ) (17166488722509,17179730592566), powerIntervalFromScaled (207335204133259049/125000000000000000:ℚ) (20876386303330,20898323793930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535)⟩,⟨powerIntervalFromScaled (207645462230537153/125000000000000000:ℚ) (20921841164257,20943891420379), powerIntervalFromScaled (235086287762109049/125000000000000000:ℚ) (25061494170501,25094371288311)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327), powerIntervalFromScaled (22493621767/12848736000:ℚ) (34088333588456,34279759082009)⟩,⟨powerIntervalFromScaled (190813020211569023/125000000000000000:ℚ) (18501079963615,18517329502261), powerIntervalFromScaled (1645155442456904101/1000000000000000000:ℚ) (20629220582162,20650547383993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357851069957/205579776000:ℚ) (33665186916258,33852305337227), powerIntervalFromScaled (240728908029/137053184000:ℚ) (34336787824163,34530753561983)⟩,⟨powerIntervalFromScaled (194121323980331523/125000000000000000:ℚ) (18969488026706,18986826356771), powerIntervalFromScaled (1670254890454304101/1000000000000000000:ℚ) (21088594655780,21111059805420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481)⟩,⟨powerIntervalFromScaled (221589561977294023/125000000000000000:ℚ) (22996256455115,23023598679531), powerIntervalFromScaled (1896647054504104101/1000000000000000000:ℚ) (25371376517988,25405105651238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (34088333588456,34279759082009), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089)⟩,⟨powerIntervalFromScaled (1565489678893741411/1000000000000000000:ℚ) (19192324425406,19210186560180), powerIntervalFromScaled (1686240030506131581/1000000000000000000:ℚ) (21382800034441,21406001776659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (240728908029/137053184000:ℚ) (34336787824163,34530753561983), powerIntervalFromScaled (36433565413/20557977600:ℚ) (35015603386846,35216551574172)⟩,⟨powerIntervalFromScaled (1590335102464441411/1000000000000000000:ℚ) (19636966203278,19655884541200), powerIntervalFromScaled (1709662582914431581/1000000000000000000:ℚ) (21816183294318,21840480609769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327)⟩,⟨powerIntervalFromScaled (1814399622397741411/1000000000000000000:ℚ) (23786953947085,23816385148714), powerIntervalFromScaled (1940485022829931581/1000000000000000000:ℚ) (26228811444990,26264926104040)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089), powerIntervalFromScaled (22910402641/12848736000:ℚ) (35486843555491,35692674798864)⟩,⟨powerIntervalFromScaled (1604547944637274201/1000000000000000000:ℚ) (19892750436617,19912282911251), powerIntervalFromScaled (863704118509370529/500000000000000000:ℚ) (22146331583920,22171471777611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36433565413/20557977600:ℚ) (35015603386846,35216551574172), powerIntervalFromScaled (735155892433/411159552000:ℚ) (35701645868326,35909712525674)⟩,⟨powerIntervalFromScaled (1627731338841874201/1000000000000000000:ℚ) (20312187228385,20332736923562), powerIntervalFromScaled (874556004849870529/500000000000000000:ℚ) (22552218363850,22578404436993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327), powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538)⟩,⟨powerIntervalFromScaled (1856160173996474201/1000000000000000000:ℚ) (24587443901730,24619028259906), powerIntervalFromScaled (992205794393070529/500000000000000000:ℚ) (27096856774831,27135427338432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (35486843555491,35692674798864), powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709)⟩,⟨powerIntervalFromScaled (1643677795171595951/1000000000000000000:ℚ) (20602275142024,20623535623139), powerIntervalFromScaled (442164695661997793/250000000000000000:ℚ) (22919731969941,22946874064457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (735155892433/411159552000:ℚ) (35701645868326,35909712525674), powerIntervalFromScaled (123606746101/68526592000:ℚ) (36394927444531,36610249475062)⟩,⟨powerIntervalFromScaled (1665158026455095951/1000000000000000000:ℚ) (20995055432286,21017287617030), powerIntervalFromScaled (447150443470822793/250000000000000000:ℚ) (23296602641428,23324733852920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514)⟩,⟨powerIntervalFromScaled (1897996952610895951/1000000000000000000:ℚ) (25397646273472,25431447884844), powerIntervalFromScaled (507106359332122793/250000000000000000:ℚ) (27975431718424,28016528499268)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795)⟩,⟨powerIntervalFromScaled (13147485115447067/7812500000000000:ℚ) (21320818121127,21343864197053), powerIntervalFromScaled (452497604749400219/250000000000000000:ℚ) (23702920286328,23732127667723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123606746101/68526592000:ℚ) (36394927444531,36610249475062), powerIntervalFromScaled (748125060779/411159552000:ℚ) (37095460204704,37318175389082)⟩,⟨powerIntervalFromScaled (53206684997285143/31250000000000000:ℚ) (21685477458897,21709443047535), powerIntervalFromScaled (457032627656575219/250000000000000000:ℚ) (24049241154792,24079373672750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154)⟩,⟨powerIntervalFromScaled (7577768706346971/3906250000000000:ℚ) (26217483133448,26253566010870), powerIntervalFromScaled (518131321233375219/250000000000000000:ℚ) (28864457552723,28908150795908)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795), powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750)⟩,⟨powerIntervalFromScaled (1722147734667590937/1000000000000000000:ℚ) (22048301251574,22073190431245), powerIntervalFromScaled (1851401927396843821/1000000000000000000:ℚ) (24495817852975,24527153842528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748125060779/411159552000:ℚ) (37095460204704,37318175389082), powerIntervalFromScaled (94326205619/51394944000:ℚ) (37803256152766,38033503144094)⟩,⟨powerIntervalFromScaled (1740097801832790937/1000000000000000000:ℚ) (22383362145115,22409111833173), powerIntervalFromScaled (1867696885931243821/1000000000000000000:ℚ) (24810041068071,24842230846833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384)⟩,⟨powerIntervalFromScaled (1981894540696890937/1000000000000000000:ℚ) (27046878561272,27085306632767), powerIntervalFromScaled (2116709878360243821/1000000000000000000:ℚ) (29763857517562,29810217399142)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291)⟩,⟨powerIntervalFromScaled (1761485631947802219/1000000000000000000:ℚ) (22784648583203,22811438295136), powerIntervalFromScaled (1892892117743561673/1000000000000000000:ℚ) (25298348097195,25331875950014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94326205619/51394944000:ℚ) (37803256152766,38033503144094), powerIntervalFromScaled (2029584611/1096425472:ℚ) (38518327208653,38756245527472)⟩,⟨powerIntervalFromScaled (1777608481775402219/1000000000000000000:ℚ) (23088620409068,23116204672528), powerIntervalFromScaled (1907299595461661673/1000000000000000000:ℚ) (25578911575738,25613214354719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384), powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652)⟩,⟨powerIntervalFromScaled (2023953092705802219/1000000000000000000:ℚ) (27885758544511,27926595652292), powerIntervalFromScaled (2160977993479661673/1000000000000000000:ℚ) (30673556719725,30722653345331)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38745554056462,38985922961765)⟩,⟨powerIntervalFromScaled (1817964005318981761/1000000000000000000:ℚ) (23854954325010,23884566953865), powerIntervalFromScaled (1896888135704949447/1000000000000000000:ℚ) (25376067466851,25409809539552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2029584611/1096425472:ℚ) (38518327208653,38756245527472), powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38878594604365,39120401176861)⟩,⟨powerIntervalFromScaled (1832218071930081761/1000000000000000000:ℚ) (24127495111265,24157837663207), powerIntervalFromScaled (1910335957214549447/1000000000000000000:ℚ) (25638163302634,25672630301763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151)⟩,⟨powerIntervalFromScaled (2083156631441481761/1000000000000000000:ℚ) (29080075388186,29124404309689), powerIntervalFromScaled (2166364778243549447/1000000000000000000:ℚ) (30784836580939,30834270655493)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38745554056462,38985922961765), powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810)⟩,⟨powerIntervalFromScaled (183786748002361549/100000000000000000:ℚ) (24235780380609,24266414169395), powerIntervalFromScaled (958752031139494107/500000000000000000:ℚ) (25778211902355,25813067833680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1528673042423/822319104000:ℚ) (38878594604365,39120401176861), powerIntervalFromScaled (383789406649/205579776000:ℚ) (39240685209613,39486415238982)⟩,⟨powerIntervalFromScaled (185117153481391549/100000000000000000:ℚ) (24491384066847,24522708050261), powerIntervalFromScaled (964990799148094107/500000000000000000:ℚ) (26022562651392,26058099778242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377)⟩,⟨powerIntervalFromScaled (210442437041991549/100000000000000000:ℚ) (29512914896311,29558526792536), powerIntervalFromScaled (1094186334517844107/500000000000000000:ℚ) (31240779743238,31291602425589)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810), powerIntervalFromScaled (48113100089/25697472000:ℚ) (39490873238817,39739323215242)⟩,⟨powerIntervalFromScaled (1857787656009517269/1000000000000000000:ℚ) (24618807649135,24650477136629), powerIntervalFromScaled (1938138773836465943/1000000000000000000:ℚ) (26182695583349,26218680907943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383789406649/205579776000:ℚ) (39240685209613,39486415238982), powerIntervalFromScaled (513880736923/274106368000:ℚ) (39604600491341,39854289287838)⟩,⟨powerIntervalFromScaled (1870131268024517269/1000000000000000000:ℚ) (24857091729443,24889409843474), powerIntervalFromScaled (1949635381096065943/1000000000000000000:ℚ) (26408905136490,26445525987540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377), powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080)⟩,⟨powerIntervalFromScaled (2125709926524117269/1000000000000000000:ℚ) (29948112466747,29995023486927), powerIntervalFromScaled (2210400538120265943/1000000000000000000:ℚ) (31699228668959,31751457193581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (39490873238817,39739323215242), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921)⟩,⟨powerIntervalFromScaled (1877724405643778687/1000000000000000000:ℚ) (25004027342370,25036747056889), powerIntervalFromScaled (1958792132914395739/1000000000000000000:ℚ) (26589509680296,26626639924106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513880736923/274106368000:ℚ) (39604600491341,39854289287838), powerIntervalFromScaled (774063397471/411159552000:ℚ) (39970341911484,40224024892120)⟩,⟨powerIntervalFromScaled (1889097130896178687/1000000000000000000:ℚ) (25224607632507,25257932548436), powerIntervalFromScaled (1969297154234295739/1000000000000000000:ℚ) (26797180139546,26834898284188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373)⟩,⟨powerIntervalFromScaled (2147013168246778687/1000000000000000000:ℚ) (30385659463043,30433885745290), powerIntervalFromScaled (2232448243959595739/1000000000000000000:ℚ) (32160174668928,32213826261063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921), powerIntervalFromScaled (48529880963/25697472000:ℚ) (40243915247629,40500595971801)⟩,⟨powerIntervalFromScaled (1897677602714270353/1000000000000000000:ℚ) (25391430782663,25425215242015), powerIntervalFromScaled (989732001788665417/500000000000000000:ℚ) (26998645472473,27036936152673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (774063397471/411159552000:ℚ) (39970341911484,40224024892120), powerIntervalFromScaled (310922275823/164463820800:ℚ) (40337910927003,40595623615248)⟩,⟨powerIntervalFromScaled (1908068984244770353/1000000000000000000:ℚ) (25593921417135,25628265778345), powerIntervalFromScaled (994483383961015417/500000000000000000:ℚ) (27187377148344,27226206128829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771)⟩,⟨powerIntervalFromScaled (2168333965531170353/1000000000000000000:ℚ) (30825547347767,30875105019027), powerIntervalFromScaled (1127257823287165417/500000000000000000:ℚ) (32623609151705,32678701027294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (40243915247629,40500595971801), powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972)⟩,⟨powerIntervalFromScaled (1917647122403958111/1000000000000000000:ℚ) (25781009400184,25815873111614), powerIntervalFromScaled (1000077125694938249/500000000000000000:ℚ) (27410094345297,27449560970221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310922275823/164463820800:ℚ) (40337910927003,40595623615248), powerIntervalFromScaled (65045665137/34263296000:ℚ) (40707308989928,40969087015414)⟩,⟨powerIntervalFromScaled (1927046690341358111/1000000000000000000:ℚ) (25965022829575,26000399251521), powerIntervalFromScaled (1004322036967038249/500000000000000000:ℚ) (27579485754432,27619439085813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771), powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237)⟩,⟨powerIntervalFromScaled (2189672189745458111/1000000000000000000:ℚ) (31267767680257,31318672856253), powerIntervalFromScaled (1138301303758188249/500000000000000000:ℚ) (33089523621399,33146072987009)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972), powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708)⟩,⟨powerIntervalFromScaled (1937632841265393717/1000000000000000000:ℚ) (26172754730257,26208712190405), powerIntervalFromScaled (505215685847394103/250000000000000000:ℚ) (27823847787743,27864505856818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65045665137/34263296000:ℚ) (40707308989928,40969087015414), powerIntervalFromScaled (1567580547461/822319104000:ℚ) (41078537547386,41344416645618)⟩,⟨powerIntervalFromScaled (1946030112886393717/1000000000000000000:ℚ) (26337901718828,26374322789005), powerIntervalFromScaled (507082231395144103/250000000000000000:ℚ) (27973495650760,28014586820844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220)⟩,⟨powerIntervalFromScaled (2211027713656393717/1000000000000000000:ℚ) (31712312114407,31764580899599), powerIntervalFromScaled (574677247460194103/250000000000000000:ℚ) (33557909675504,33615933728262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514)⟩,⟨powerIntervalFromScaled (97881731859820491/50000000000000000:ℚ) (26566658410805,26603724105658), powerIntervalFromScaled (2041589348060150117/1000000000000000000:ℚ) (28239897389842,28281762393523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1567580547461/822319104000:ℚ) (41078537547386,41344416645618), powerIntervalFromScaled (787032565817/411159552000:ℚ) (41451598041646,41721614053709)⟩,⟨powerIntervalFromScaled (98250955849210491/50000000000000000:ℚ) (26712548034317,26750026312227), powerIntervalFromScaled (2048021177679650117/1000000000000000000:ℚ) (28369396629410,28411639098705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220), powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701)⟩,⟨powerIntervalFromScaled (111620020570240491/50000000000000000:ℚ) (32159172396554,32212820884090), powerIntervalFromScaled (2320834658078850117/1000000000000000000:ℚ) (34028759002824,34088274930353)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164)⟩,⟨powerIntervalFromScaled (49441309735378139/25000000000000000:ℚ) (26962712179859,27000900584703), powerIntervalFromScaled (2062333935305634767/1000000000000000000:ℚ) (28658234840271,28701322259976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (787032565817/411159552000:ℚ) (41451598041646,41721614053709), powerIntervalFromScaled (526849905269/274106368000:ℚ) (41826491910153,42100680782419)⟩,⟨powerIntervalFromScaled (49600339227960639/25000000000000000:ℚ) (27088951823633,27127499840763), powerIntervalFromScaled (2067720686531134767/1000000000000000000:ℚ) (28767178579403,28810585781071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228)⟩,⟨powerIntervalFromScaled (56344753962023139/25000000000000000:ℚ) (32608340363417,32663384635090), powerIntervalFromScaled (2342979478212034767/1000000000000000000:ℚ) (34502063381465,34563088361818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164), powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750)⟩,⟨powerIntervalFromScaled (499421494609533271/250000000000000000:ℚ) (27360907873192,27400233452571), powerIntervalFromScaled (1041548188212813441/500000000000000000:ℚ) (29078851924031,29123177232081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526849905269/274106368000:ℚ) (41826491910153,42100680782419), powerIntervalFromScaled (79351714999/41115955200:ℚ) (42203220585563,42481618369408)⟩,⟨powerIntervalFromScaled (500753334282183271/250000000000000000:ℚ) (27467103230384,27506733490173), powerIntervalFromScaled (1043713654945713441/500000000000000000:ℚ) (29166831484590,29211416824398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959)⟩,⟨powerIntervalFromScaled (568799207925258271/250000000000000000:ℚ) (33059807940117,33116264066319), powerIntervalFromScaled (1182571658823263441/500000000000000000:ℚ) (34977814676889,35040365878487)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720)⟩,⟨powerIntervalFromScaled (1008867643028065417/500000000000000000:ℚ) (27761237421983,27801714629659), powerIntervalFromScaled (2103876544089875177/1000000000000000000:ℚ) (29501740520179,29547319179737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79351714999/41115955200:ℚ) (42203220585563,42481618369408), powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42581785495776,42864428347294)⟩,⟨powerIntervalFromScaled (1011009145093215417/500000000000000000:ℚ) (27846992492063,27887717469880), powerIntervalFromScaled (2107140906947275177/1000000000000000000:ℚ) (29568345421572,29614122277848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704)⟩,⟨powerIntervalFromScaled (1148310154591815417/500000000000000000:ℚ) (33513567138229,33571451177914), powerIntervalFromScaled (2387326045188275177/1000000000000000000:ℚ) (35456004840026,35520099421596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927)⟩,⟨powerIntervalFromScaled (1018900097656425261/500000000000000000:ℚ) (28163692850611,28205336129518), powerIntervalFromScaled (2124674312315326619/1000000000000000000:ℚ) (29926892599676,29973740064686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42581785495776,42864428347294), powerIntervalFromScaled (15686308513/8061952000:ℚ) (42962188063978,43249112243694)⟩,⟨powerIntervalFromScaled (1020514149386175261/500000000000000000:ℚ) (28228609938030,28270442081147), powerIntervalFromScaled (2126861338292026619/1000000000000000000:ℚ) (29971710557728,30018692281315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958)⟩,⟨powerIntervalFromScaled (1159030235163875261/500000000000000000:ℚ) (33969610053941,34028938054577), powerIntervalFromScaled (2409527531018426619/1000000000000000000:ℚ) (35936625905440,36002281015953)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667)⟩,⟨powerIntervalFromScaled (64308768452580287/31250000000000000:ℚ) (28568266274478,28611090056683), powerIntervalFromScaled (429097911288391943/200000000000000000:ℚ) (30354300223261,30402431938393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15686308513/8061952000:ℚ) (42962188063978,43249112243694), powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43344429708670,43635671581262)⟩,⟨powerIntervalFromScaled (16094087770739603/7812500000000000:ℚ) (28611945987539,28654897715111), powerIntervalFromScaled (429317693180291943/200000000000000000:ℚ) (30376917149280,30425117063494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958), powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946)⟩,⟨powerIntervalFromScaled (9138739046055739/3906250000000000:ℚ) (34427928866225,34488716863760), powerIntervalFromScaled (486349529333971943/200000000000000000:ℚ) (36419669989559,36486902768175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1038988178524687231/500000000000000000:ℚ) (28974949897932,29018968604600), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43344429708670,43635671581262), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1039531485433387231/500000000000000000:ℚ) (28996991147823,29041074850861), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1180495183732437231/500000000000000000:ℚ) (34888515835094,34950779853914), powerIntervalFromScaled (2453986265004383797/1000000000000000000:ℚ) (36905129288967,36973956864974)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (7588043039/25697472000:ℚ) (683166630263,691551059384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569)⟩,⟨powerIntervalFromScaled (85955091826065771/250000000000000000:ℚ) (2111596188053,2116280529392), powerIntervalFromScaled (315133740975747427/500000000000000000:ℚ) (5104859098822,5109752391073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7588043039/25697472000:ℚ) (683166630263,691551059384), powerIntervalFromScaled (21292850629/51394944000:ℚ) (1439095127260,1451832013596)⟩,⟨powerIntervalFromScaled (95480651950390771/250000000000000000:ℚ) (2460914579677,2465835895023), powerIntervalFromScaled (329195257733947427/500000000000000000:ℚ) (5440005634333,5444726836315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334)⟩,⟨powerIntervalFromScaled (93389198631940771/250000000000000000:ℚ) (2382789619706,2387664457831), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786)⟩,⟨powerIntervalFromScaled (243740678565529513/500000000000000000:ℚ) (3511341628492,3516581961487), powerIntervalFromScaled (156948881771785317/250000000000000000:ℚ) (5075721307857,5080628109699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21292850629/51394944000:ℚ) (1439095127260,1451832013596), powerIntervalFromScaled (48702465809/102789888000:ℚ) (1933397826413,1947893554076)⟩,⟨powerIntervalFromScaled (265014376701029513/500000000000000000:ℚ) (3966511876853,3971741633283), powerIntervalFromScaled (166439233033510317/250000000000000000:ℚ) (5528889794062,5533560345563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950)⟩,⟨powerIntervalFromScaled (259287473007329513/500000000000000000:ℚ) (3842275358088,3847515768923), powerIntervalFromScaled (164356392863835317/250000000000000000:ℚ) (5428395985502,5433123651227)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091)⟩,⟨powerIntervalFromScaled (540605652543894803/1000000000000000000:ℚ) (4082331287865,4087546114048), powerIntervalFromScaled (611462034502442527/1000000000000000000:ℚ) (4884513588218,4889503067203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48702465809/102789888000:ℚ) (1933397826413,1947893554076), powerIntervalFromScaled (103521696169/205579776000:ℚ) (2210610250051,2225828349250)⟩,⟨powerIntervalFromScaled (585248542327994803/1000000000000000000:ℚ) (4582506116568,4587604288823), powerIntervalFromScaled (653905409449342527/1000000000000000000:ℚ) (5386109422316,5390860331827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011)⟩,⟨powerIntervalFromScaled (572052493751894803/1000000000000000000:ℚ) (4432778313577,4437919971885), powerIntervalFromScaled (642483422974942527/1000000000000000000:ℚ) (5249617329142,5254440019544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (273207689544347831/500000000000000000:ℚ) (4146392055011,4151596603668), powerIntervalFromScaled (616641904880596209/1000000000000000000:ℚ) (4944902214986,4949866714694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103521696169/205579776000:ℚ) (2210610250051,2225828349250), powerIntervalFromScaled (1370480759/2569747200:ℚ) (2508196689871,2524014031755)⟩,⟨powerIntervalFromScaled (296532145153897831/500000000000000000:ℚ) (4671918731486,4676987596920), powerIntervalFromScaled (661201183814196209/1000000000000000000:ℚ) (5473866239067,5478568387692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (648033765321996209/1000000000000000000:ℚ) (5315806427171,5320594932060)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647)⟩,⟨powerIntervalFromScaled (136931402066841113/250000000000000000:ℚ) (4160882404961,4166084432543), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1370480759/2569747200:ℚ) (2508196689871,2524014031755), powerIntervalFromScaled (115755225271/205579776000:ℚ) (2826392520384,2842672793324)⟩,⟨powerIntervalFromScaled (149071961049916113/250000000000000000:ℚ) (4708953794566,4714009804392), powerIntervalFromScaled (13278574287451247/20000000000000000:ℚ) (5506788168193,5511471505638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224)⟩,⟨powerIntervalFromScaled (144800664227416113/250000000000000000:ℚ) (4513713512703,4518832544070), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517)⟩,⟨powerIntervalFromScaled (544547261601318721/1000000000000000000:ℚ) (4125759221814,4130967235673), powerIntervalFromScaled (153393604919887687/250000000000000000:ℚ) (4909112375545,4914091807057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115755225271/205579776000:ℚ) (2826392520384,2842672793324), powerIntervalFromScaled (60935994911/102789888000:ℚ) (3165422825048,3182016992241)⟩,⟨powerIntervalFromScaled (594927128128918721/1000000000000000000:ℚ) (4693309494569,4698370985646), powerIntervalFromScaled (165524234765962687/250000000000000000:ℚ) (5484671388130,5489367393831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085)⟩,⟨powerIntervalFromScaled (575692012344518721/1000000000000000000:ℚ) (4473917935541,4479048353173), powerIntervalFromScaled (161257434074112687/250000000000000000:ℚ) (5279950418318,5284757588842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324)⟩,⟨powerIntervalFromScaled (107378694012358619/200000000000000000:ℚ) (4041563109920,4046783732364), powerIntervalFromScaled (605354314758896449/1000000000000000000:ℚ) (4813607399964,4818624850366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60935994911/102789888000:ℚ) (3165422825048,3182016992241), powerIntervalFromScaled (127988754373/205579776000:ℚ) (3525503356876,3542250076085)⟩,⟨powerIntervalFromScaled (117798494957138619/200000000000000000:ℚ) (4625269336218,4630353799049), powerIntervalFromScaled (655717608328496449/1000000000000000000:ℚ) (5407865832253,5412604841669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212)⟩,⟨powerIntervalFromScaled (113493723314598619/200000000000000000:ℚ) (4381133910857,4386288909516), powerIntervalFromScaled (636492828586496449/1000000000000000000:ℚ) (5178470569724,5183328680325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961)⟩,⟨powerIntervalFromScaled (524779706822140109/1000000000000000000:ℚ) (3909423001739,3914658353222), powerIntervalFromScaled (74087408042240071/125000000000000000:ℚ) (4667730768865,4672801061767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127988754373/205579776000:ℚ) (3525503356876,3542250076085), powerIntervalFromScaled (33526379731/51394944000:ℚ) (3906841366351,3923567376600)⟩,⟨powerIntervalFromScaled (578496734758240109/1000000000000000000:ℚ) (4505702527437,4510823891220), powerIntervalFromScaled (80600678248390071/125000000000000000:ℚ) (5277276110303,5282084659129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561)⟩,⟨powerIntervalFromScaled (554543964362140109/1000000000000000000:ℚ) (4236544514791,4241732216374), powerIntervalFromScaled (77910322681590071/125000000000000000:ℚ) (5022660735654,5027591525874)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769)⟩,⟨powerIntervalFromScaled (464411170267678621/1000000000000000000:ℚ) (3271925554809,3277138332469), powerIntervalFromScaled (59598855540773903/100000000000000000:ℚ) (4705511439059,4710568661335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33526379731/51394944000:ℚ) (3906841366351,3923567376600), powerIntervalFromScaled (73169524013/102789888000:ℚ) (4734080530796,4750199427813)⟩,⟨powerIntervalFromScaled (521051172763278621/1000000000000000000:ℚ) (3869029235554,3874267829328), powerIntervalFromScaled (64973690808153903/100000000000000000:ℚ) (5336168853929,5340946605214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836)⟩,⟨powerIntervalFromScaled (491814909160978621/1000000000000000000:ℚ) (3556901742202,3562144633990), powerIntervalFromScaled (62577406643143903/100000000000000000:ℚ) (5051932545986,5056850200783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (103483909706644511/250000000000000000:ℚ) (2767045490156,2772115837777), powerIntervalFromScaled (544147203311815623/1000000000000000000:ℚ) (4121344886877,4126553623041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73169524013/102789888000:ℚ) (4734080530796,4750199427813), powerIntervalFromScaled (19821572141/25697472000:ℚ) (5648653447358,5663337635109)⟩,⟨powerIntervalFromScaled (118266571323819511/250000000000000000:ℚ) (3361124144876,3366350012816), powerIntervalFromScaled (600867621455315623/1000000000000000000:ℚ) (4761727698986,4766764673895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (571593488122915623/1000000000000000000:ℚ) (4427598368790,4432741403978)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251782182523362769/500000000000000000:ℚ) (3681349406906,3686595080774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19821572141/25697472000:ℚ) (5648653447358,5663337635109), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (281412327632212769/500000000000000000:ℚ) (4329006466707,4334174050997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1121767322427/2000000000000:ℚ) (4307277273807,4312449840941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (32055101243/25697472000:ℚ) (16227618362561,16263531419241)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4986631419241/10000000000000:ℚ) (3629273692740,3634518943715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6030728045111/10000000000000:ℚ) (4787204240454,4792231727537)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331)⟩,⟨powerIntervalFromScaled (425248574001178621/1000000000000000000:ℚ) (2877884753296,2882996855234), powerIntervalFromScaled (863988996668015623/1000000000000000000:ℚ) (8081956848968,8084409574056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32055101243/25697472000:ℚ) (16227618362561,16263531419241), powerIntervalFromScaled (4130998061/3023232000:ℚ) (19811980805329,19873928988102)⟩,⟨powerIntervalFromScaled (363452951800678621/1000000000000000000:ℚ) (2289494560451,2294309100543), powerIntervalFromScaled (806288573345115623/1000000000000000000:ℚ) (7307891748475,7311158331912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846)⟩,⟨powerIntervalFromScaled (467143699984578621/1000000000000000000:ℚ) (3300005393956,3305222661807), powerIntervalFromScaled (934420217819515623/1000000000000000000:ℚ) (9059227969020,9060503439967)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618)⟩,⟨powerIntervalFromScaled (145258186312558619/200000000000000000:ℚ) (6276113863765,6280281145721), powerIntervalFromScaled (122420958429565071/125000000000000000:ℚ) (9700886136344,9701305916199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4130998061/3023232000:ℚ) (19811980805329,19873928988102), powerIntervalFromScaled (1172565589/822319104:ℚ) (21750633746226,21827946623726)⟩,⟨powerIntervalFromScaled (133807112585418619/200000000000000000:ℚ) (5568595133181,5573242399153), powerIntervalFromScaled (115596303005915071/125000000000000000:ℚ) (8923275700566,8924724318086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009)⟩,⟨powerIntervalFromScaled (159233794198718619/200000000000000000:ℚ) (7174673870265,7178069075009), powerIntervalFromScaled (133220161034452571/125000000000000000:ℚ) (10970657123938,10972107436119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (213598004734016113/250000000000000000:ℚ) (7951524786128,7954122331329), powerIntervalFromScaled (282127350316312687/250000000000000000:ℚ) (11922605468949,11925597573188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172565589/822319104:ℚ) (21750633746226,21827946623726), powerIntervalFromScaled (19085932897/12848736000:ℚ) (23788006085513,23882323168879)⟩,⟨powerIntervalFromScaled (200059624538666113/250000000000000000:ℚ) (7228154127510,7231498116706), powerIntervalFromScaled (269397126997537687/250000000000000000:ℚ) (11148188223258,11149917406676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698)⟩,⟨powerIntervalFromScaled (235017821487666113/250000000000000000:ℚ) (9139142297857,9140314633461), powerIntervalFromScaled (308027979068012687/250000000000000000:ℚ) (13547363224811,13553233606108)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810)⟩,⟨powerIntervalFromScaled (509686561253547831/500000000000000000:ℚ) (10283027255177,10283436788472), powerIntervalFromScaled (1170487988400296209/1000000000000000000:ℚ) (12573113985649,12577222728628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19085932897/12848736000:ℚ) (23788006085513,23882323168879), powerIntervalFromScaled (311491690903/205579776000:ℚ) (24843953646470,24947404629372)⟩,⟨powerIntervalFromScaled (484443151017297831/500000000000000000:ℚ) (9550029110240,9550655650946), powerIntervalFromScaled (1121622671756496209/1000000000000000000:ℚ) (11816923015092,11819738428231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698), powerIntervalFromScaled (9426566813/6046464000:ℚ) (26445151054974,26562844068218)⟩,⟨powerIntervalFromScaled (561038898744297831/500000000000000000:ℚ) (11823898210222,11826725243722), powerIntervalFromScaled (1283166615641096209/1000000000000000000:ℚ) (14371517268318,14378956436557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990)⟩,⟨powerIntervalFromScaled (1085286089175794803/1000000000000000000:ℚ) (11264209196633,11266122816527), powerIntervalFromScaled (1242317008889642527/1000000000000000000:ℚ) (13710880782539,13717056855817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311491690903/205579776000:ℚ) (24843953646470,24947404629372), powerIntervalFromScaled (158804227727/102789888000:ℚ) (25924867855158,26037882811561)⟩,⟨powerIntervalFromScaled (1036846741899994803/1000000000000000000:ℚ) (10540411167574,10541202802932), powerIntervalFromScaled (1195653473246742527/1000000000000000000:ℚ) (12968223289070,12973033913595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9426566813/6046464000:ℚ) (26445151054974,26562844068218), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757)⟩,⟨powerIntervalFromScaled (1196966482750394803/1000000000000000000:ℚ) (12988942760548,12993790671132), powerIntervalFromScaled (1364388381066342527/1000000000000000000:ℚ) (15713519633992,15723656336879)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932)⟩,⟨powerIntervalFromScaled (1150979097754113803/1000000000000000000:ℚ) (12269457554160,12273038908752), powerIntervalFromScaled (328496684263310317/250000000000000000:ℚ) (14876335808336,14884769536659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158804227727/102789888000:ℚ) (25924867855158,26037882811561), powerIntervalFromScaled (64745044001/41115955200:ℚ) (27030841135477,27153856689212)⟩,⟨powerIntervalFromScaled (1104731159676113803/1000000000000000000:ℚ) (11558958283464,11561348101859), powerIntervalFromScaled (317418028445310317/250000000000000000:ℚ) (14152205233393,14159220175982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580)⟩,⟨powerIntervalFromScaled (1271945928464813803/1000000000000000000:ℚ) (14189085289420,14196171233035), powerIntervalFromScaled (361442272404510317/250000000000000000:ℚ) (17095081620607,17108166649108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229)⟩,⟨powerIntervalFromScaled (608216974437479513/500000000000000000:ℚ) (13297351154292,13302759611134), powerIntervalFromScaled (55419061816155339/40000000000000000:ℚ) (16068022855238,16078900103043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64745044001/41115955200:ℚ) (27030841135477,27153856689212), powerIntervalFromScaled (82460496139/51394944000:ℚ) (28161964480452,28295423722584)⟩,⟨powerIntervalFromScaled (586261111178679513/500000000000000000:ℚ) (12604910209123,12609074786299), powerIntervalFromScaled (53746354941575339/40000000000000000:ℚ) (15367464464801,15376889299799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379)⟩,⟨powerIntervalFromScaled (673499714920079513/500000000000000000:ℚ) (15423068268136,15432606740486), powerIntervalFromScaled (61091587468755339/40000000000000000:ℚ) (18514929562489,18531211052592)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229), powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382)⟩,⟨powerIntervalFromScaled (1304678567059837611/1000000000000000000:ℚ) (14723298992266,14731428591686), powerIntervalFromScaled (699712027116197427/500000000000000000:ℚ) (16303841371657,16315217446091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82460496139/51394944000:ℚ) (28161964480452,28295423722584), powerIntervalFromScaled (39164749039/24185856000:ℚ) (28736985483257,28875834727779)⟩,⟨powerIntervalFromScaled (1263248702538537611/1000000000000000000:ℚ) (14048183170294,14054998592409), powerIntervalFromScaled (679455325636047427/500000000000000000:ℚ) (15621841319631,15631788360611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379), powerIntervalFromScaled (342555631909/205579776000:ℚ) (30593846589807,30750458232302)⟩,⟨powerIntervalFromScaled (1445156377795237611/1000000000000000000:ℚ) (17084544693734,17097606614560), powerIntervalFromScaled (773186500862197427/500000000000000000:ℚ) (18852380407621,18869444959704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231)⟩,⟨powerIntervalFromScaled (668919859642211281/500000000000000000:ℚ) (15270754250583,15279982125061), powerIntervalFromScaled (717190773543821373/500000000000000000:ℚ) (16899580025639,16912237834121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39164749039/24185856000:ℚ) (28736985483257,28875834727779), powerIntervalFromScaled (335958749107/205579776000:ℚ) (29318327500809,29462679909537)⟩,⟨powerIntervalFromScaled (648852832444661281/500000000000000000:ℚ) (14608981124641,14616885023744), powerIntervalFromScaled (697604877409121373/500000000000000000:ℚ) (16232474643497,16243699238036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342555631909/205579776000:ℚ) (30593846589807,30750458232302), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973)⟩,⟨powerIntervalFromScaled (741695887772161281/500000000000000000:ℚ) (17745957725893,17760487923853), powerIntervalFromScaled (793273414880921373/500000000000000000:ℚ) (19568964624298,19587720490113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192)⟩,⟨powerIntervalFromScaled (1370933940916108739/1000000000000000000:ℚ) (15823289316576,15833654114096), powerIntervalFromScaled (146928129345798327/100000000000000000:ℚ) (17500954851799,17514936983206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (335958749107/205579776000:ℚ) (29318327500809,29462679909537), powerIntervalFromScaled (135606852553/82231910400:ℚ) (29906001526021,30055971047041)⟩,⟨powerIntervalFromScaled (1332132419389608739/1000000000000000000:ℚ) (15176088520629,15185124446521), powerIntervalFromScaled (143148856204288327/100000000000000000:ℚ) (16850025249737,16862575280940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151)⟩,⟨powerIntervalFromScaled (1521639200275408739/1000000000000000000:ℚ) (18415377970554,18431430122223), powerIntervalFromScaled (162674362905388327/100000000000000000:ℚ) (20294261751558,20314767718507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845)⟩,⟨powerIntervalFromScaled (1403959262141882697/1000000000000000000:ℚ) (16380751701533,16392291522526), powerIntervalFromScaled (1504121142964332937/1000000000000000000:ℚ) (18107809388137,18123157870577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135606852553/82231910400:ℚ) (29906001526021,30055971047041), powerIntervalFromScaled (171037756829/102789888000:ℚ) (30500018471042,30655719833997)⟩,⟨powerIntervalFromScaled (1366527097430482697/1000000000000000000:ℚ) (15749359848358,15759570904815), powerIntervalFromScaled (1467745029879532937/1000000000000000000:ℚ) (17474344746556,17488267645779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196)⟩,⟨powerIntervalFromScaled (1559896858037582697/1000000000000000000:ℚ) (19092673215372,19110300647572), powerIntervalFromScaled (1666961436299432937/1000000000000000000:ℚ) (21028137311231,21050451820326)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100)⟩,⟨powerIntervalFromScaled (287382752295601309/200000000000000000:ℚ) (16942992361027,16955744758302), powerIntervalFromScaled (1538898998489169573/1000000000000000000:ℚ) (18719990531842,18736746831911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (171037756829/102789888000:ℚ) (30500018471042,30655719833997), powerIntervalFromScaled (690267791867/411159552000:ℚ) (31100389168570,31261937880018)⟩,⟨powerIntervalFromScaled (280177575545241309/200000000000000000:ℚ) (16328653260727,16340082104544), powerIntervalFromScaled (1503977167480969573/1000000000000000000:ℚ) (18105288291502,18120631036765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196), powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543)⟩,⟨powerIntervalFromScaled (319632600329161309/200000000000000000:ℚ) (19777714581084,19796970269437), powerIntervalFromScaled (1707198339833469573/1000000000000000000:ℚ) (21770460066435,21794641210199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100), powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336)⟩,⟨powerIntervalFromScaled (7348977818104019/5000000000000000:ℚ) (17509865513682,17523867492520), powerIntervalFromScaled (1573612813774104853/1000000000000000000:ℚ) (19337348367311,19355553389540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (690267791867/411159552000:ℚ) (31100389168570,31261937880018), powerIntervalFromScaled (348192278209/205579776000:ℚ) (31707124373133,31874636711971)⟩,⟨powerIntervalFromScaled (7176064920931519/5000000000000000:ℚ) (16913830362222,16926519202431), powerIntervalFromScaled (1540183033837604853/1000000000000000000:ℚ) (18742714392693,18759523507277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154)⟩,⟨powerIntervalFromScaled (8182179642810019/5000000000000000:ℚ) (20470376334231,20491312901866), powerIntervalFromScaled (1747452477255904853/1000000000000000000:ℚ) (22521101844140,22547207364679)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517)⟩,⟨powerIntervalFromScaled (187825354679621023/125000000000000000:ℚ) (18081228474466,18096516492859), powerIntervalFromScaled (1608260591175965429/1000000000000000000:ℚ) (19959736007642,19979430094104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348192278209/205579776000:ℚ) (31707124373133,31874636711971), powerIntervalFromScaled (702501320969/411159552000:ℚ) (32320234762338,32493827775293)⟩,⟨powerIntervalFromScaled (183687585490633523/125000000000000000:ℚ) (17504756015584,17518746612834), powerIntervalFromScaled (1576360735553565429/1000000000000000000:ℚ) (19386484726451,19404806277682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917)⟩,⟨powerIntervalFromScaled (209339247364246023/125000000000000000:ℚ) (21170535715051,21193205431458), powerIntervalFromScaled (1787722033215965429/1000000000000000000:ℚ) (23279937371754,23308024658994)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377)⟩,⟨powerIntervalFromScaled (193618720061011287/125000000000000000:ℚ) (18898091056450,18915262348921), powerIntervalFromScaled (1612262984772426843/1000000000000000000:ℚ) (20032028121278,20051896983074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702501320969/411159552000:ℚ) (32320234762338,32493827775293), powerIntervalFromScaled (1411119406489/822319104000:ℚ) (32629183967202,32805861448467)⟩,⟨powerIntervalFromScaled (189670656475661287/125000000000000000:ℚ) (18340190052025,18356069502173), powerIntervalFromScaled (1581142326081426843/1000000000000000000:ℚ) (19472078518689,19490603484454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917), powerIntervalFromScaled (726065647171/411159552000:ℚ) (34741971200872,34940097375602)⟩,⟨powerIntervalFromScaled (215826437505948787/125000000000000000:ℚ) (22131475527219,22156577640885), powerIntervalFromScaled (1794565918794926843/1000000000000000000:ℚ) (23409681970957,23438111672816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273)⟩,⟨powerIntervalFromScaled (391363976226740771/250000000000000000:ℚ) (19191722164234,19209582878312), powerIntervalFromScaled (407343358276488597/250000000000000000:ℚ) (20341999762413,20362622233753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411119406489/822319104000:ℚ) (32629183967202,32805861448467), powerIntervalFromScaled (8857726069/5139494400:ℚ) (32939730938093,33119522435274)⟩,⟨powerIntervalFromScaled (383661051470340771/250000000000000000:ℚ) (18644754119090,18661335837438), powerIntervalFromScaled (399760369576513597/250000000000000000:ℚ) (19793529493975,19812823177766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726065647171/411159552000:ℚ) (34741971200872,34940097375602), powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026)⟩,⟨powerIntervalFromScaled (436480732312090771/250000000000000000:ℚ) (22492434447627,22518465810141), powerIntervalFromScaled (453634572720313597/250000000000000000:ℚ) (23789598294376,23819036546018)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970)⟩,⟨powerIntervalFromScaled (1581942652203081173/1000000000000000000:ℚ) (19486416420111,19504975512735), powerIntervalFromScaled (205808255617546549/125000000000000000:ℚ) (20653129106845,20674514796798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8857726069/5139494400:ℚ) (32939730938093,33119522435274), powerIntervalFromScaled (1423352935591/822319104000:ℚ) (33251876988616,33434812144058)⟩,⟨powerIntervalFromScaled (1551913103630181173/1000000000000000000:ℚ) (18950702300622,18967996643009), powerIntervalFromScaled (202116539218646549/125000000000000000:ℚ) (20116469715138,20136543197599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026), powerIntervalFromScaled (732366321533/411159552000:ℚ) (35405634142084,35610621812544)⟩,⟨powerIntervalFromScaled (1765234979727081173/1000000000000000000:ℚ) (22855224448696,22882198124449), powerIntervalFromScaled (229314160074721549/125000000000000000:ℚ) (24171470343934,24201931085055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966)⟩,⟨powerIntervalFromScaled (1598409787109043383/1000000000000000000:ℚ) (19782156975817,19801423335228), powerIntervalFromScaled (66541623561209781/40000000000000000:ℚ) (20965398894152,20987557341898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1423352935591/822319104000:ℚ) (33251876988616,33434812144058), powerIntervalFromScaled (714734850071/411159552000:ℚ) (33565623427791,33751731978308)⟩,⟨powerIntervalFromScaled (1569171741689043383/1000000000000000000:ℚ) (19258018749227,19276036014933), powerIntervalFromScaled (65392584554577781/40000000000000000:ℚ) (20440883017265,20461747322054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (35405634142084,35610621812544), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318)⟩,⟨powerIntervalFromScaled (1784547457035843383/1000000000000000000:ℚ) (23219831140261,23247760148828), powerIntervalFromScaled (74179627158617781/40000000000000000:ℚ) (24555283493015,24586780618973)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966), powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529)⟩,⟨powerIntervalFromScaled (1614857096738025761/1000000000000000000:ℚ) (20078927143596,20098909589375), powerIntervalFromScaled (1680596836685814823/1000000000000000000:ℚ) (21278792022551,21301732697392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (714734850071/411159552000:ℚ) (33565623427791,33751731978308), powerIntervalFromScaled (84446262629/48371712000:ℚ) (33880971560090,34070283336696)⟩,⟨powerIntervalFromScaled (1586419919020225761/1000000000000000000:ℚ) (19566687783125,19585438214861), powerIntervalFromScaled (1652688162602514823/1000000000000000000:ℚ) (20766753398682,20788419492434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318), powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362)⟩,⟨powerIntervalFromScaled (1803860169020625761/1000000000000000000:ℚ) (23586240284024,23615137600119), powerIntervalFromScaled (1874470279469114823/1000000000000000000:ℚ) (24941023264770,24973570626502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724)⟩,⟨powerIntervalFromScaled (203910546317012153/125000000000000000:ℚ) (20376710392583,20397417675695), powerIntervalFromScaled (848817280860225439/500000000000000000:ℚ) (21593291545350,21617023846725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84446262629/48371712000:ℚ) (33880971560090,34070283336696), powerIntervalFromScaled (360425807311/205579776000:ℚ) (34197922685472,34390467613116)⟩,⟨powerIntervalFromScaled (200457179607949653/125000000000000000:ℚ) (19876693882038,19896187665941), powerIntervalFromScaled (835276373179825439/500000000000000000:ℚ) (21094065016947,21116543809236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580)⟩,⟨powerIntervalFromScaled (227896615721637153/125000000000000000:ℚ) (23954437789815,23984316343245), powerIntervalFromScaled (947225939003025439/500000000000000000:ℚ) (25328675328465,25362286732417)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446)⟩,⟨powerIntervalFromScaled (164769140023508843/100000000000000000:ℚ) (20675490345286,20696931148134), powerIntervalFromScaled (1714653540400604101/1000000000000000000:ℚ) (21908880667530,21933413925031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360425807311/205579776000:ℚ) (34197922685472,34390467613116), powerIntervalFromScaled (289563998759/164463820800:ℚ) (34516478099416,34712286196716)⟩,⟨powerIntervalFromScaled (162088409869038843/100000000000000000:ℚ) (20188021683230,20208268948856), powerIntervalFromScaled (1688408153927604101/1000000000000000000:ℚ) (21422802184989,21446104528291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802)⟩,⟨powerIntervalFromScaled (184248553958558843/100000000000000000:ℚ) (24324409712012,24355282387640), powerIntervalFromScaled (1914435272836204101/1000000000000000000:ℚ) (25718225495980,25752914704033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446), powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451)⟩,⟨powerIntervalFromScaled (208009747475994023/125000000000000000:ℚ) (20975250774231,20997433710701), powerIntervalFromScaled (69266142055867907/40000000000000000:ℚ) (22225542742449,22250886215841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289563998759/164463820800:ℚ) (34516478099416,34712286196716), powerIntervalFromScaled (726968379173/411159552000:ℚ) (34836639092957,35035740471938)⟩,⟨powerIntervalFromScaled (204762463769806523/125000000000000000:ℚ) (20500655977692,20521666798021), powerIntervalFromScaled (68250167057815907/40000000000000000:ℚ) (21752949367396,21777086057063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802), powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827)⟩,⟨powerIntervalFromScaled (232724728113244023/125000000000000000:ℚ) (24696142246073,24728021883779), powerIntervalFromScaled (77376810581371907/40000000000000000:ℚ) (26109659718427,26145440447828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388)⟩,⟨powerIntervalFromScaled (1680443905423236613/1000000000000000000:ℚ) (21275975598674,21298909214192), powerIntervalFromScaled (1748634375736031581/1000000000000000000:ℚ) (22543261268661,22569424147907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726968379173/411159552000:ℚ) (34836639092957,35035740471938), powerIntervalFromScaled (1460053522897/822319104000:ℚ) (35158406952721,35360831818554)⟩,⟨powerIntervalFromScaled (1655304079067936613/1000000000000000000:ℚ) (20814581706461,20836366097896), powerIntervalFromScaled (1724090607352631581/1000000000000000000:ℚ) (22084491176842,22109472951073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459)⟩,⟨powerIntervalFromScaled (1881109598293936613/1000000000000000000:ℚ) (25069621725185,25102521119830), powerIntervalFromScaled (1954406655943131581/1000000000000000000:ℚ) (26502964082889,26539850006189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823)⟩,⟨powerIntervalFromScaled (1696788975403941411/1000000000000000000:ℚ) (21577648881485,21601341653073), powerIntervalFromScaled (353119159351180509/200000000000000000:ℚ) (22862019886833,22889011292120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1460053522897/822319104000:ℚ) (35158406952721,35360831818554), powerIntervalFromScaled (183271285931/102789888000:ℚ) (35481782960953,35687561611698)⟩,⟨powerIntervalFromScaled (1672497015320241411/1000000000000000000:ℚ) (21129783957101,21152351879471), powerIntervalFromScaled (348383448468680509/200000000000000000:ℚ) (22417412370631,22443249910447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547)⟩,⟨powerIntervalFromScaled (1900420678379841411/1000000000000000000:ℚ) (25444834617061,25478766518452), powerIntervalFromScaled (394878850425660509/200000000000000000:ℚ) (26898124809276,26936129554264)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823), powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276)⟩,⟨powerIntervalFromScaled (428278247546142983/250000000000000000:ℚ) (21880254826089,21904715162422), powerIntervalFromScaled (891268800029970529/500000000000000000:ℚ) (23181802376795,23209631358564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183271285931/102789888000:ℚ) (35481782960953,35687561611698), powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35806768395559,36015931221903)⟩,⟨powerIntervalFromScaled (422419582718842983/250000000000000000:ℚ) (21446247960266,21469609316838), powerIntervalFromScaled (879866939661320529/500000000000000000:ℚ) (22751697847377,22778401776602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547), powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017)⟩,⟨powerIntervalFromScaled (479932721455742983/250000000000000000:ℚ) (25821767520810,25856744633674), powerIntervalFromScaled (997191430167020529/500000000000000000:ℚ) (27295128247281,27334265396928)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276), powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259)⟩,⟨powerIntervalFromScaled (69484075310808437/40000000000000000:ℚ) (22327329772407,22352935054722), powerIntervalFromScaled (356676389614932233/200000000000000000:ℚ) (23197776021884,23225647008160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35806768395559,36015931221903), powerIntervalFromScaled (2950690868549/1644638208000:ℚ) (35969865045917,36180731385447)⟩,⟨powerIntervalFromScaled (68581358808492437/40000000000000000:ℚ) (21906658447096,21931186041819), powerIntervalFromScaled (352203851078692233/200000000000000000:ℚ) (22775874513070,22802641376254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017), powerIntervalFromScaled (1518288375143/822319104000:ℚ) (38302525689285,38538122368413)⟩,⟨powerIntervalFromScaled (77869046950852437/40000000000000000:ℚ) (26351605532469,26388065139479), powerIntervalFromScaled (399351670738012233/200000000000000000:ℚ) (27342429783643,27381702408533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246)⟩,⟨powerIntervalFromScaled (1745288498118574201/1000000000000000000:ℚ) (22480547035865,22506547662851), powerIntervalFromScaled (1791796780283087231/1000000000000000000:ℚ) (23357158224080,23385449183969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2950690868549/1644638208000:ℚ) (35969865045917,36180731385447), powerIntervalFromScaled (29568076331/16446382080:ℚ) (36133364530130,36345942015138)⟩,⟨powerIntervalFromScaled (1723157504748974201/1000000000000000000:ℚ) (22067107942603,22092045229966), powerIntervalFromScaled (1769877525172287231/1000000000000000000:ℚ) (22942707881041,22969910024737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1518288375143/822319104000:ℚ) (38302525689285,38538122368413), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916)⟩,⟨powerIntervalFromScaled (1956423569085774201/1000000000000000000:ℚ) (26542756089259,26579754296300), powerIntervalFromScaled (2006709496750087231/1000000000000000000:ℚ) (27540857823652,27580700035363)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052)⟩,⟨powerIntervalFromScaled (175346976585361357/100000000000000000:ℚ) (22633990924615,22660388978302), powerIntervalFromScaled (450051640245572793/250000000000000000:ℚ) (23516785036410,23545498174055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29568076331/16446382080:ℚ) (36133364530130,36345942015138), powerIntervalFromScaled (2962924397651/1644638208000:ℚ) (36297267006730,36511563281015)⟩,⟨powerIntervalFromScaled (173177805744561357/100000000000000000:ℚ) (22227867171061,22253216615744), powerIntervalFromScaled (444683288619647793/250000000000000000:ℚ) (23109871330163,23137511356382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916), powerIntervalFromScaled (101639269967/54821273600:ℚ) (38651485648959,38890839301153)⟩,⟨powerIntervalFromScaled (196612067497871357/100000000000000000:ℚ) (26734332079182,26771872061433), powerIntervalFromScaled (504165189123097793/250000000000000000:ℚ) (27739735973114,27780151116545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242)⟩,⟨powerIntervalFromScaled (352329132341399523/200000000000000000:ℚ) (22787659510339,22814457064207), powerIntervalFromScaled (361722252856245951/200000000000000000:ℚ) (23676654485861,23705791996731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962924397651/1644638208000:ℚ) (36297267006730,36511563281015), powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36461572633981,36677595352836)⟩,⟨powerIntervalFromScaled (348079121090779523/200000000000000000:ℚ) (22388934333953,22414698393547), powerIntervalFromScaled (357517223788125951/200000000000000000:ℚ) (23277363027147,23305443530770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101639269967/54821273600:ℚ) (38651485648959,38890839301153), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445)⟩,⟨powerIntervalFromScaled (395163493935359523/200000000000000000:ℚ) (26926331870930,26964416797907), powerIntervalFromScaled (405322421940305951/200000000000000000:ℚ) (27939062575631,27980053990072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136)⟩,⟨powerIntervalFromScaled (1769816161533694619/1000000000000000000:ℚ) (22941550872834,22968749991818), powerIntervalFromScaled (227126358052511717/125000000000000000:ℚ) (23836764607484,23866328678375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36461572633981,36677595352836), powerIntervalFromScaled (175009289809/96743424000:ℚ) (36626281569884,36844038400076)⟩,⟨powerIntervalFromScaled (1749010126045294619/1000000000000000000:ℚ) (22550307640951,22576488765956), powerIntervalFromScaled (224554549289261717/125000000000000000:ℚ) (23445181146824,23473704715599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445), powerIntervalFromScaled (1530889723867/822319104000:ℚ) (39002165993642,39245309789816)⟩,⟨powerIntervalFromScaled (1985513931525194619/1000000000000000000:ℚ) (27118753840725,27157386876282), powerIntervalFromScaled (254570441661011717/125000000000000000:ℚ) (28138835982266,28180407001398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808)⟩,⟨powerIntervalFromScaled (1777981241311495951/1000000000000000000:ℚ) (23095663099946,23123265840441), powerIntervalFromScaled (182540533576908017/100000000000000000:ℚ) (23997113444313,24027106253352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (175009289809/96743424000:ℚ) (36626281569884,36844038400076), powerIntervalFromScaled (372659336413/205579776000:ℚ) (36791393972178,37010892591933)⟩,⟨powerIntervalFromScaled (1757621596610895951/1000000000000000000:ℚ) (22711985309840,22738585943672), powerIntervalFromScaled (180528395648158017/100000000000000000:ℚ) (23613323872067,23642293086607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530889723867/822319104000:ℚ) (39002165993642,39245309789816), powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992)⟩,⟨powerIntervalFromScaled (1995210038986695951/1000000000000000000:ℚ) (27311596372249,27350780674574), powerIntervalFromScaled (204651500428748017/100000000000000000:ℚ) (28339054551467,28381208503357)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808), powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088)⟩,⟨powerIntervalFromScaled (893070438569455881/500000000000000000:ℚ) (23249994287474,23278002697336), powerIntervalFromScaled (458448663206725219/250000000000000000:ℚ) (24157699047283,24188122763926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372659336413/205579776000:ℚ) (36791393972178,37010892591933), powerIntervalFromScaled (597478291171/328927641600:ℚ) (36956909998336,37178158097326)⟩,⟨powerIntervalFromScaled (883114997329855881/500000000000000000:ℚ) (22873965566426,22900988145410), powerIntervalFromScaled (453532195362675219/250000000000000000:ℚ) (23781789393691,23811206827477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992), powerIntervalFromScaled (1537190398229/822319104000:ℚ) (39354568071951,39601535281401)⟩,⟨powerIntervalFromScaled (1002452885319955881/500000000000000000:ℚ) (27504857856540,27544596578154), powerIntervalFromScaled (514116624964550219/250000000000000000:ℚ) (28539716648973,28582456856073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559)⟩,⟨powerIntervalFromScaled (1794295045234919909/1000000000000000000:ℚ) (23404542539101,23432958657655), powerIntervalFromScaled (368435758043916057/200000000000000000:ℚ) (24318519475146,24349376260188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (597478291171/328927641600:ℚ) (36956909998336,37178158097326), powerIntervalFromScaled (1496754110203/822319104000:ℚ) (37122829805573,37345835084899)⟩,⟨powerIntervalFromScaled (1774835297817819909/1000000000000000000:ℚ) (23036246644444,23063693597822), powerIntervalFromScaled (364594169070716057/200000000000000000:ℚ) (23950575910381,23980444129758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1537190398229/822319104000:ℚ) (39354568071951,39601535281401), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174)⟩,⟨powerIntervalFromScaled (2014601105179319909/1000000000000000000:ℚ) (27698536691943,27738832979698), powerIntervalFromScaled (413283599456216057/200000000000000000:ℚ) (28740820647743,28784150426887)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563)⟩,⟨powerIntervalFromScaled (112652732621082709/62500000000000000:ℚ) (23559305966315,23588131824356), powerIntervalFromScaled (370111544539872781/200000000000000000:ℚ) (24479572794406,24510864799978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1496754110203/822319104000:ℚ) (37122829805573,37345835084899), powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37289153550841,37513923723017)⟩,⟨powerIntervalFromScaled (111464842739188959/62500000000000000:ℚ) (23198826785474,23226700535403), powerIntervalFromScaled (366362024888952781/200000000000000000:ℚ) (24119681628585,24150003192765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174), powerIntervalFromScaled (514497024197/274106368000:ℚ) (39708693228015,39959517218149)⟩,⟨powerIntervalFromScaled (126518501338295209/62500000000000000:ℚ) (27892631283994,27933488279076), powerIntervalFromScaled (415273894791592781/200000000000000000:ℚ) (28942364927878,28986287590278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199)⟩,⟨powerIntervalFromScaled (28290420057841009/15625000000000000:ℚ) (23714282688327,23743520308130), powerIntervalFromScaled (1858931425143841707/1000000000000000000:ℚ) (24640857079239,24672586448815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37289153550841,37513923723017), powerIntervalFromScaled (751435437377/411159552000:ℚ) (37455881390835,37682424179771)⟩,⟨powerIntervalFromScaled (56001141579503893/31250000000000000:ℚ) (23361704238861,23390007200416), powerIntervalFromScaled (1840646595101041707/1000000000000000000:ℚ) (24289104762456,24319882223515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (39708693228015,39959517218149), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869)⟩,⟨powerIntervalFromScaled (63562203070672643/31250000000000000:ℚ) (28087140045375,28128560883299), powerIntervalFromScaled (2086320907410841707/1000000000000000000:ℚ) (29144347876547,29188866727791)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325)⟩,⟨powerIntervalFromScaled (1818724507101021367/1000000000000000000:ℚ) (23869470832007,23899122227325), powerIntervalFromScaled (1867299872554343821/1000000000000000000:ℚ) (24802370411421,24834539279817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751435437377/411159552000:ℚ) (37455881390835,37682424179771), powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37623013481988,37851336622980)⟩,⟨powerIntervalFromScaled (1800632415939721367/1000000000000000000:ℚ) (23524877261631,23553611842804), powerIntervalFromScaled (1849480233819843821/1000000000000000000:ℚ) (24458843533755,24490079436636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869), powerIntervalFromScaled (91164220409/48371712000:ℚ) (40064542801509,40319257037582)⟩,⟨powerIntervalFromScaled (2043684514758921367/1000000000000000000:ℚ) (28282061395823,28324049206432), powerIntervalFromScaled (2096272275280043821/1000000000000000000:ℚ) (29346767887897,29391886227945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558)⟩,⟨powerIntervalFromScaled (1826856568823191811/1000000000000000000:ℚ) (24024868531801,24054935707874), powerIntervalFromScaled (1875663040055376691/1000000000000000000:ℚ) (24964110880256,24996721373637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37623013481988,37851336622980), powerIntervalFromScaled (301797527861/164463820800:ℚ) (37790549980477,38020661220188)⟩,⟨powerIntervalFromScaled (1809225118096691811/1000000000000000000:ℚ) (23688344118399,23717512720102), powerIntervalFromScaled (1858311017218376691/1000000000000000000:ℚ) (24628896171781,24660593054289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (40064542801509,40319257037582), powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247)⟩,⟨powerIntervalFromScaled (2053378050048791811/1000000000000000000:ℚ) (28477393762048,28519951669513), powerIntervalFromScaled (2106223555324276691/1000000000000000000:ℚ) (29549623363005,29595344486191)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558), powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275)⟩,⟨powerIntervalFromScaled (917491522835746091/500000000000000000:ℚ) (24180473929666,24210958883223), powerIntervalFromScaled (117751306430786279/62500000000000000:ℚ) (25126076582495,25159130818375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (301797527861/164463820800:ℚ) (37790549980477,38020661220188), powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37958491042224,38190398138667)⟩,⟨powerIntervalFromScaled (908907307604946091/500000000000000000:ℚ) (23852103081301,23881708097369), powerIntervalFromScaled (116696182626986279/62500000000000000:ℚ) (24799260913274,24831421306081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532)⟩,⟨powerIntervalFromScaled (1031535541692596091/500000000000000000:ℚ) (28673135577676,28716266700496), powerIntervalFromScaled (132260920338642529/62500000000000000:ℚ) (29752912709779,29799239904802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614)⟩,⟨powerIntervalFromScaled (1843103914562290937/1000000000000000000:ℚ) (24336285174984,24367189894251), powerIntervalFromScaled (189237343643282899/100000000000000000:ℚ) (25288265622283,25321765709532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37958491042224,38190398138667), powerIntervalFromScaled (94694025241/51394944000:ℚ) (38126836822893,38360547545418)⟩,⟨powerIntervalFromScaled (1826400885584790937/1000000000000000000:ℚ) (24016152429915,24046196247103), powerIntervalFromScaled (187596392511322899/100000000000000000:ℚ) (24969936002360,25002562429003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814)⟩,⟨powerIntervalFromScaled (2072763594130790937/1000000000000000000:ℚ) (28869285283162,28912992734160), powerIntervalFromScaled (212612576355282899/100000000000000000:ℚ) (29956634342908,30003570892834)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476)⟩,⟨powerIntervalFromScaled (1851219152525179333/1000000000000000000:ℚ) (24492300424516,24523626889219), powerIntervalFromScaled (1900720616162061673/1000000000000000000:ℚ) (25450676111074,25484624149916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94694025241/51394944000:ℚ) (38126836822893,38360547545418), powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38295587477895,38531109607174)⟩,⟨powerIntervalFromScaled (1834983907636379333/1000000000000000000:ℚ) (24180490451173,24210975449165), powerIntervalFromScaled (1884786003431861673/1000000000000000000:ℚ) (25140919690459,25174014667338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181)⟩,⟨powerIntervalFromScaled (2082455561756279333/1000000000000000000:ℚ) (29065841325726,29110128212052), powerIntervalFromScaled (2136076647832561673/1000000000000000000:ℚ) (30160786683769,30208335866026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522)⟩,⟨powerIntervalFromScaled (232416092087616371/125000000000000000:ℚ) (24648517842309,24680268023677), powerIntervalFromScaled (477265604421161291/250000000000000000:ℚ) (25613306167565,25647704249587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38295587477895,38531109607174), powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38464743162384,38702084490396)⟩,⟨powerIntervalFromScaled (230445457486053871/125000000000000000:ℚ) (24345115439299,24376043990701), powerIntervalFromScaled (473401283518011291/250000000000000000:ℚ) (25312210236210,25345776272593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436)⟩,⟨powerIntervalFromScaled (261518370729891371/125000000000000000:ℚ) (29262802159281,29307671582408), powerIntervalFromScaled (536506839119011291/250000000000000000:ℚ) (30365368160377,30413533246756)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180)⟩,⟨powerIntervalFromScaled (1867432644341074091/1000000000000000000:ℚ) (24804935599640,24837111460414), powerIntervalFromScaled (958699408361416451/500000000000000000:ℚ) (25776153917644,25811004125796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38464743162384,38702084490396), powerIntervalFromScaled (609711820273/328927641600:ℚ) (38634304031263,38873472361279)⟩,⟨powerIntervalFromScaled (1852140120971974091/1000000000000000000:ℚ) (24510025695716,24541400166064), powerIntervalFromScaled (951210647116366451/500000000000000000:ℚ) (25483805905412,25517845503431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092)⟩,⟨powerIntervalFromScaled (2101837786062674091/1000000000000000000:ℚ) (29460166244360,29505621300086), powerIntervalFromScaled (1077988933907016451/500000000000000000:ℚ) (30570377207310,30619161463959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640)⟩,⟨powerIntervalFromScaled (1875530852807102219/1000000000000000000:ℚ) (24961551874956,24994155369390), powerIntervalFromScaled (962864894557455943/500000000000000000:ℚ) (25939217494309,25974521902906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (609711820273/328927641600:ℚ) (38634304031263,38873472361279), powerIntervalFromScaled (763668966479/411159552000:ℚ) (38804270239185,39045273385749)⟩,⟨powerIntervalFromScaled (1860713269625102219/1000000000000000000:ℚ) (24675219528991,24707042276750), powerIntervalFromScaled (955617230612905943/500000000000000000:ℚ) (25655704970931,25690220625585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378)⟩,⟨powerIntervalFromScaled (2111528002215302219/1000000000000000000:ℚ) (29657932048056,29703975826500), powerIntervalFromScaled (1082964080144355943/500000000000000000:ℚ) (30775812265639,30825218953064)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640), powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858)⟩,⟨powerIntervalFromScaled (1883623339568595371/1000000000000000000:ℚ) (25118364853783,25151397927652), powerIntervalFromScaled (1934055310814249447/1000000000000000000:ℚ) (26102495037597,26138255712328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763668966479/411159552000:ℚ) (38804270239185,39045273385749), powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38974641940549,39217487729470)⟩,⟨powerIntervalFromScaled (1869283084691495371/1000000000000000000:ℚ) (24840695254750,24872968631318), powerIntervalFromScaled (1920044612475449447/1000000000000000000:ℚ) (25827905712645,25862899911797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240)⟩,⟨powerIntervalFromScaled (2121217594189295371/1000000000000000000:ℚ) (29856098043947,29902733629552), powerIntervalFromScaled (2175878212452449447/1000000000000000000:ℚ) (30981671782862,31031704155922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556)⟩,⟨powerIntervalFromScaled (1891710082203481761/1000000000000000000:ℚ) (25275372728695,25308837319298), powerIntervalFromScaled (1942375357888954941/1000000000000000000:ℚ) (26265984694542,26302203692468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38974641940549,39217487729470), powerIntervalFromScaled (1533454697509/822319104000:ℚ) (39145419289504,39390115557835)⟩,⟨powerIntervalFromScaled (1877849545119681761/1000000000000000000:ℚ) (25006451195614,25039177545322), powerIntervalFromScaled (1928851725516854941/1000000000000000000:ℚ) (26000406417358,26035881641740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339)⟩,⟨powerIntervalFromScaled (2130906541980081761/1000000000000000000:ℚ) (30054662712035,30101893183565), powerIntervalFromScaled (2185828002967254941/1000000000000000000:ℚ) (31187954212845,31238615520753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223)⟩,⟨powerIntervalFromScaled (75991642335832829/40000000000000000:ℚ) (25432573699215,25466471735381), powerIntervalFromScaled (975344953260144107/500000000000000000:ℚ) (26429684619096,26466363988657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1533454697509/822319104000:ℚ) (39145419289504,39390115557835), powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39316602439950,39563157035977)⟩,⟨powerIntervalFromScaled (75456505198460829/40000000000000000:ℚ) (25172485681113,25205667341229), powerIntervalFromScaled (968827888997844107/500000000000000000:ℚ) (26173205378749,26209164101959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052)⟩,⟨powerIntervalFromScaled (85623793027392829/40000000000000000:ℚ) (30253624538672,30301452969213), powerIntervalFromScaled (1097888755301594107/500000000000000000:ℚ) (31394658015750,31445951502067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115)⟩,⟨powerIntervalFromScaled (190786624593601549/100000000000000000:ℚ) (25589965971780,25624299373875), powerIntervalFromScaled (1958998933001644681/1000000000000000000:ℚ) (26593592972065,26630734753084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39316602439950,39563157035977), powerIntervalFromScaled (4528151359/2418585600:ℚ) (39488191545540,39736612328765)⟩,⟨powerIntervalFromScaled (189497231837241549/100000000000000000:ℚ) (25338797047644,25372436348370), powerIntervalFromScaled (1946456747666644681/1000000000000000000:ℚ) (26346300897287,26382745585791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052), powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477)⟩,⟨powerIntervalFromScaled (215028242550231549/100000000000000000:ℚ) (30452982016511,30501411473467), powerIntervalFromScaled (2205726714237844681/1000000000000000000:ℚ) (31601781657974,31653710560611)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258)⟩,⟨powerIntervalFromScaled (1915935622719196101/1000000000000000000:ℚ) (25747547759668,25782318439596), powerIntervalFromScaled (1967302413738065943/1000000000000000000:ℚ) (26757707921061,26795314144745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4528151359/2418585600:ℚ) (39488191545540,39736612328765), powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39660186759677,39910481600804)⟩,⟨powerIntervalFromScaled (1903528589609596101/1000000000000000000:ℚ) (25505383638382,25539482902862), powerIntervalFromScaled (1955254612392665943/1000000000000000000:ℚ) (26519691280172,26556624393305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477), powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432)⟩,⟨powerIntervalFromScaled (2159969321731496101/1000000000000000000:ℚ) (30652733644432,30701767189529), powerIntervalFromScaled (2215675592855465943/1000000000000000000:ℚ) (31809323612094,31861891163308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445)⟩,⟨powerIntervalFromScaled (1923999166744417269/1000000000000000000:ℚ) (25905317282931,25940527144142), powerIntervalFromScaled (30868755081948427/15625000000000000:ℚ) (26922027640429,26960100329375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39660186759677,39910481600804), powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39832588235520,40084765016440)⟩,⟨powerIntervalFromScaled (1912081423030917269/1000000000000000000:ℚ) (25672243803208,25706805347528), powerIntervalFromScaled (61376542192006229/31250000000000000:ℚ) (26693374841272,26730798831236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452)⟩,⟨powerIntervalFromScaled (2169655494770417269/1000000000000000000:ℚ) (30852877927475,30902518616759), powerIntervalFromScaled (69550753923293729/31250000000000000:ℚ) (32017282356792,32070491783185)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445), powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240)⟩,⟨powerIntervalFromScaled (1932056856113932833/1000000000000000000:ℚ) (26063272768344,26098923705842), powerIntervalFromScaled (1983892644146295739/1000000000000000000:ℚ) (27086550311196,27125091479395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39832588235520,40084765016440), powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (40005396125980,40259462739756)⟩,⟨powerIntervalFromScaled (1920630798095232833/1000000000000000000:ℚ) (25839375898671,25874402031860), powerIntervalFromScaled (1972840938997895739/1000000000000000000:ℚ) (26867349901049,26905267212918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798)⟩,⟨powerIntervalFromScaled (2179340925116132833/1000000000000000000:ℚ) (31053413376798,31103664260634), powerIntervalFromScaled (2235572291502095739/1000000000000000000:ℚ) (32225656376814,32279510899330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980)⟩,⟨powerIntervalFromScaled (1940108669032278687/1000000000000000000:ℚ) (26221412449345,26257506349687), powerIntervalFromScaled (1992179347175943657/1000000000000000000:ℚ) (27251274121005,27290285773845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (40005396125980,40259462739756), powerIntervalFromScaled (775902495581/411159552000:ℚ) (40178610583725,40434574934577)⟩,⟨powerIntervalFromScaled (1929176694360078687/1000000000000000000:ℚ) (26006778287893,26042271311925), powerIntervalFromScaled (1981629357135643657/1000000000000000000:ℚ) (27041614786497,27080027858214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450)⟩,⟨powerIntervalFromScaled (2189025593362978687/1000000000000000000:ℚ) (31254338509598,31305202632668), powerIntervalFromScaled (2245520070022943657/1000000000000000000:ℚ) (32434444162882,32488946996806)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769)⟩,⟨powerIntervalFromScaled (243519322975627713/125000000000000000:ℚ) (26379734565967,26416273307273), powerIntervalFromScaled (1000230205587065417/500000000000000000:ℚ) (27416197264061,27455681398331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775902495581/411159552000:ℚ) (40178610583725,40434574934577), powerIntervalFromScaled (24877813975/13157105664:ℚ) (40352231761177,40610101764471)⟩,⟨powerIntervalFromScaled (242214886435215213/125000000000000000:ℚ) (26174449340521,26210411550320), powerIntervalFromScaled (995207291422165417/500000000000000000:ℚ) (27216167831090,27255079093470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114)⟩,⟨powerIntervalFromScaled (274838685025265213/125000000000000000:ℚ) (31455651849056,31507132250364), powerIntervalFromScaled (1127733720254315417/500000000000000000:ℚ) (32643644211666,32698798566622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488)⟩,⟨powerIntervalFromScaled (1956194578838570353/1000000000000000000:ℚ) (26538237364796,26575222816753), powerIntervalFromScaled (401747162617678213/200000000000000000:ℚ) (27581317941081,27621276544976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24877813975/13157105664:ℚ) (40352231761177,40610101764471), powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40526259810516,40786043392744)⟩,⟨powerIntervalFromScaled (1946257969214070353/1000000000000000000:ℚ) (26342387432661,26378821116101), powerIntervalFromScaled (399839318902798213/200000000000000000:ℚ) (27391007374701,27430419251433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114), powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219)⟩,⟨powerIntervalFromScaled (2208392566420870353/1000000000000000000:ℚ) (31657351924289,31709451637155), powerIntervalFromScaled (453082876492298213/200000000000000000:ℚ) (32853255025709,32909064105659)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789)⟩,⟨powerIntervalFromScaled (982114316319304351/500000000000000000:ℚ) (26696919098896,26734353122766), powerIntervalFromScaled (1008502764985788249/500000000000000000:ℚ) (27746634359224,27787069412350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40526259810516,40786043392744), powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40700694883680,40962399982450)⟩,⟨powerIntervalFromScaled (977396653703804351/500000000000000000:ℚ) (26510590946812,26547498384720), powerIntervalFromScaled (1003987685318838249/500000000000000000:ℚ) (27566131763560,27606046671203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920)⟩,⟨powerIntervalFromScaled (1109037416450654351/500000000000000000:ℚ) (31859437270276,31912159322339), powerIntervalFromScaled (1137680437742338249/500000000000000000:ℚ) (33063275113369,33119742116611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098)⟩,⟨powerIntervalFromScaled (1972256723809958111/1000000000000000000:ℚ) (26855778027773,26893662476393), powerIntervalFromScaled (1012634769490853279/500000000000000000:ℚ) (27912144732053,27953058205427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40700694883680,40962399982450), powerIntervalFromScaled (195504815033/102789888000:ℚ) (40875537132365,41139171696383)⟩,⟨powerIntervalFromScaled (1963325086009058111/1000000000000000000:ℚ) (26679058271814,26716441737972), powerIntervalFromScaled (1008375444905103279/500000000000000000:ℚ) (27741539350182,27781959698171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098)⟩,⟨powerIntervalFromScaled (2227756260620158111/1000000000000000000:ℚ) (32061906427817,32115253841035), powerIntervalFromScaled (1142653449640853279/500000000000000000:ℚ) (33273702988776,33330831107943)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098), powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616)⟩,⟨powerIntervalFromScaled (396055766211002247/200000000000000000:ℚ) (27014812417302,27053149135096), powerIntervalFromScaled (508381954345094103/250000000000000000:ℚ) (28077847279460,28119241135519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195504815033/102789888000:ℚ) (40875537132365,41139171696383), powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (41050786708027,41316358697084)⟩,⟨powerIntervalFromScaled (394370657011982247/200000000000000000:ℚ) (26847787802777,26885649563924), powerIntervalFromScaled (506380782681794103/250000000000000000:ℚ) (27917228493305,27958156683950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363)⟩,⟨powerIntervalFromScaled (447487366129462247/200000000000000000:ℚ) (32264757943465,32318733734112), powerIntervalFromScaled (573813108413769103/250000000000000000:ℚ) (33484537171763,33542329593821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320)⟩,⟨powerIntervalFromScaled (1988294933173493717/1000000000000000000:ℚ) (27174020539683,27212811362663), powerIntervalFromScaled (2041780342532405893/1000000000000000000:ℚ) (28243740227629,28285616420234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (41050786708027,41316358697084), powerIntervalFromScaled (314031056963/164463820800:ℚ) (41226443761882,41493961146841)⟩,⟨powerIntervalFromScaled (1980377884696293717/1000000000000000000:ℚ) (27016777941030,27055120256866), powerIntervalFromScaled (2034292072184505893/1000000000000000000:ℚ) (28093197557843,28134635986331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051)⟩,⟨powerIntervalFromScaled (2247116524145393717/1000000000000000000:ℚ) (32467990369477,32522597548147), powerIntervalFromScaled (2305197458505505893/1000000000000000000:ℚ) (33695776187817,33754236094062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320), powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962)⟩,⟨powerIntervalFromScaled (1996305009061323729/1000000000000000000:ℚ) (27333400673386,27372647429159), powerIntervalFromScaled (2050027091904950117/1000000000000000000:ℚ) (28409821808981,28452182283417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (314031056963/164463820800:ℚ) (41226443761882,41493961146841), powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41402508444907,41671979207687)⟩,⟨powerIntervalFromScaled (1988898865147723729/1000000000000000000:ℚ) (27186027094060,27224852217248), powerIntervalFromScaled (2043057693077450117/1000000000000000000:ℚ) (28269444914826,28311395969221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051), powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229)⟩,⟨powerIntervalFromScaled (2256795322368923729/1000000000000000000:ℚ) (32671602263760,32726843835362), powerIntervalFromScaled (2315141953831650117/1000000000000000000:ℚ) (33907418568030,33966549134090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073)⟩,⟨powerIntervalFromScaled (100215451885500491/50000000000000000:ℚ) (27492951103096,27532655610871), powerIntervalFromScaled (2058268043066320717/1000000000000000000:ℚ) (28576090262115,28618936955098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41402508444907,41671979207687), powerIntervalFromScaled (788136024683/411159552000:ℚ) (41578980907840,41850413041403)⟩,⟨powerIntervalFromScaled (99870810336815491/50000000000000000:ℚ) (27355533675452,27394843851619), powerIntervalFromScaled (2051819972399320717/1000000000000000000:ℚ) (28445968941330,28488435002575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229), powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694)⟩,⟨powerIntervalFromScaled (113323660333180491/50000000000000000:ℚ) (32875592189816,32931471153580), powerIntervalFromScaled (2325085899728420717/1000000000000000000:ℚ) (34119462849039,34179267244870)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41814451047742,42088505653959)⟩,⟨powerIntervalFromScaled (1006153499102787151/500000000000000000:ℚ) (27652670119660,27692834190254), powerIntervalFromScaled (2066503173685134767/1000000000000000000:ℚ) (28742543831754,28785878671439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (788136024683/411159552000:ℚ) (41578980907840,41850413041403), powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41755861301185,42029262809520)⟩,⟨powerIntervalFromScaled (1002964944938037151/500000000000000000:ℚ) (27525296104833,27565093572574), powerIntervalFromScaled (2060578889241234767/1000000000000000000:ℚ) (28622768020436,28665751462354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974)⟩,⟨powerIntervalFromScaled (1138075079232537151/500000000000000000:ℚ) (33079958716684,33136478066156), powerIntervalFromScaled (2335029276386634767/1000000000000000000:ℚ) (34331907572974,34392388962858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41814451047742,42088505653959), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708)⟩,⟨powerIntervalFromScaled (50507471743200639/25000000000000000:ℚ) (27812556020040,27853181455880), powerIntervalFromScaled (259341557691292271/125000000000000000:ℚ) (28909180768717,28953005674697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41755861301185,42029262809520), powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41933149775206,42208528673316)⟩,⟨powerIntervalFromScaled (50360997376808139/25000000000000000:ℚ) (27695312807821,27735599798701), powerIntervalFromScaled (258666802848892271/125000000000000000:ℚ) (28799840541174,28843343730469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330)⟩,⟨powerIntervalFromScaled (57145653982468139/25000000000000000:ℚ) (33284700418898,33341863141943), powerIntervalFromScaled (293121508011567271/125000000000000000:ℚ) (34544751287420,34605912829968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708), powerIntervalFromScaled (793137395171/411159552000:ℚ) (42159001169255,42436904115185)⟩,⟨powerIntervalFromScaled (1014142315775316257/500000000000000000:ℚ) (27972607107262,28013695702395), powerIntervalFromScaled (1041477942234563441/500000000000000000:ℚ) (29075999329840,29120316213153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41933149775206,42208528673316), powerIntervalFromScaled (634178878477/328927641600:ℚ) (42110846479933,42388210793821)⟩,⟨powerIntervalFromScaled (1011473101460416257/500000000000000000:ℚ) (27865582215967,27906360954526), powerIntervalFromScaled (1039043276166363441/500000000000000000:ℚ) (28977184898456,29021210194716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755)⟩,⟨powerIntervalFromScaled (1147750595389416257/500000000000000000:ℚ) (33489815876434,33547624955232), powerIntervalFromScaled (1177457121613063441/500000000000000000:ℚ) (34757992545345,34819837393491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (42159001169255,42436904115185), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034)⟩,⟨powerIntervalFromScaled (509066065759733271/250000000000000000:ℚ) (28132821690362,28174375230460), powerIntervalFromScaled (16729387363734469/8000000000000000:ℚ) (29242997777941,29287808541075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (634178878477/328927641600:ℚ) (42110846479933,42388210793821), powerIntervalFromScaled (397126394617/205579776000:ℚ) (42288951565162,42568309331817)⟩,⟨powerIntervalFromScaled (507862198526683271/250000000000000000:ℚ) (28036102766698,28077375470449), powerIntervalFromScaled (16694682057960869/8000000000000000:ℚ) (29154799493042,29199349248738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755), powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976)⟩,⟨powerIntervalFromScaled (576293808651883271/250000000000000000:ℚ) (33695303674651,33753762085705), powerIntervalFromScaled (18918846354088069/8000000000000000:ℚ) (34971629905067,35034161206069)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034), powerIntervalFromScaled (265367940847/137053184000:ℚ) (42505088213016,42786869753683)⟩,⟨powerIntervalFromScaled (2044237743649995883/1000000000000000000:ℚ) (28293198084340,28335218346703), powerIntervalFromScaled (2099385047586175177/1000000000000000000:ℚ) (29410174381777,29455480918673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397126394617/205579776000:ℚ) (42288951565162,42568309331817), powerIntervalFromScaled (187242818911/96743424000:ℚ) (42467465180455,42748824447836)⟩,⟨powerIntervalFromScaled (2039947649404195883/1000000000000000000:ℚ) (28206872903267,28248641782703), powerIntervalFromScaled (2095580517001475177/1000000000000000000:ℚ) (29332682731467,29377759291955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976), powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455)⟩,⟨powerIntervalFromScaled (2314848272574095883/1000000000000000000:ℚ) (33901162404248,33960273118375), powerIntervalFromScaled (2374796697763375177/1000000000000000000:ℚ) (35185661930195,35248882825635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (42505088213016,42786869753683), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339)⟩,⟨powerIntervalFromScaled (1026102526465865417/500000000000000000:ℚ) (28453734610108,28496223363675), powerIntervalFromScaled (263448842998290721/125000000000000000:ℚ) (29577527415984,29623331612044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187242818911/96743424000:ℚ) (42467465180455,42748824447836), powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42646387475139,42929756302164)⟩,⟨powerIntervalFromScaled (1024221374837815417/500000000000000000:ℚ) (28377891074703,28420158333296), powerIntervalFromScaled (263040288896103221/125000000000000000:ℚ) (29510833026006,29556438729531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391)⟩,⟨powerIntervalFromScaled (1162260143277265417/500000000000000000:ℚ) (34107390661214,34167156643552), powerIntervalFromScaled (298092116798940721/125000000000000000:ℚ) (35400087189594,35464000815373)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339), powerIntervalFromScaled (799070249911/411159552000:ℚ) (42852713269547,43138403739993)⟩,⟨powerIntervalFromScaled (1030083085261193509/500000000000000000:ℚ) (28614429594452,28657388599803), powerIntervalFromScaled (2115790487921926619/1000000000000000000:ℚ) (29745055161038,29791358893124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42646387475139,42929756302164), powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42825718598312,43111105054841)⟩,⟨powerIntervalFromScaled (1028467037935343509/500000000000000000:ℚ) (28549155735751,28591923569960), powerIntervalFromScaled (2113060619406726619/1000000000000000000:ℚ) (29689248794609,29735385972303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720)⟩,⟨powerIntervalFromScaled (1167095629255393509/500000000000000000:ℚ) (34313987046784,34374411256789), powerIntervalFromScaled (2394676484894626619/1000000000000000000:ℚ) (35614904257318,35679513743661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (42852713269547,43138403739993), powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417)⟩,⟨powerIntervalFromScaled (1034060538074725261/500000000000000000:ℚ) (28775281369972,28818712379336), powerIntervalFromScaled (424796851548514527/200000000000000000:ℚ) (29912755903203,29959561039648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3195361450589/1644638208000:ℚ) (42825718598312,43111105054841), powerIntervalFromScaled (160073910757/82231910400:ℚ) (43005458698837,43292870865661)⟩,⟨powerIntervalFromScaled (1032710804512975261/500000000000000000:ℚ) (28720665346831,28763935946099), powerIntervalFromScaled (424359084293394527/200000000000000000:ℚ) (29867928460864,29914599436749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113)⟩,⟨powerIntervalFromScaled (1171930585244775261/500000000000000000:ℚ) (34520950167380,34582035558827), powerIntervalFromScaled (480923066022434527/200000000000000000:ℚ) (35830111712577,35895420184025)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417), powerIntervalFromScaled (802036677281/411159552000:ℚ) (43201877426084,43491507241168)⟩,⟨powerIntervalFromScaled (1038034874814540297/500000000000000000:ℚ) (28936288275046,28980193032305), powerIntervalFromScaled (426434406378411943/200000000000000000:ℚ) (30080627934493,30127936335102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160073910757/82231910400:ℚ) (43005458698837,43292870865661), powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (43185607925348,43475053894175)⟩,⟨powerIntervalFromScaled (1036952665131890297/500000000000000000:ℚ) (28892418373978,28936193920741), powerIntervalFromScaled (426105339438551943/200000000000000000:ℚ) (30046870453939,30094077544930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983)⟩,⟨powerIntervalFromScaled (1176765002311190297/500000000000000000:ℚ) (34728278634579,34790028155563), powerIntervalFromScaled (482910690194711943/200000000000000000:ℚ) (36045708139690,36111718715105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (43201877426084,43491507241168), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587)⟩,⟨powerIntervalFromScaled (32562690169769831/15625000000000000:ℚ) (29097448653774,29141828894472), powerIntervalFromScaled (2140353788907495369/1000000000000000000:ℚ) (30248669552618,30296483068675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207594979691/1644638208000:ℚ) (43185607925348,43475053894175), powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43366166426251,43657654299687)⟩,⟨powerIntervalFromScaled (32537269074869831/15625000000000000:ℚ) (29064413288796,29108695958479), powerIntervalFromScaled (2139254426517495369/1000000000000000000:ℚ) (30226073208532,30273818724437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983), powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479)⟩,⟨powerIntervalFromScaled (36924964736313581/15625000000000000:ℚ) (34935971065050,34998387657984), powerIntervalFromScaled (2424490828496695369/1000000000000000000:ℚ) (36261692128030,36328407920591)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1041161850286037231/500000000000000000:ℚ) (29063164345428,29107443327371), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43366166426251,43657654299687), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1040618321312437231/500000000000000000:ℚ) (29041098370858,29085312211522), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1181619874507587231/500000000000000000:ℚ) (34936874323452,34999293821363), powerIntervalFromScaled (2453986265004383797/1000000000000000000:ℚ) (36905129288967,36973956864974)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T3Pack4Fast.wy smallRowParametersB9T3Pack4Fast.wz smallRowParametersB9T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(6484584173/6424368000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4737353273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4215561273129/8000000000000:ℚ)):ℝ)*|v|^p+(((55413/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5242626273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3675962273129/8000000000000:ℚ)):ℝ)*|v|^p+(((279797/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
