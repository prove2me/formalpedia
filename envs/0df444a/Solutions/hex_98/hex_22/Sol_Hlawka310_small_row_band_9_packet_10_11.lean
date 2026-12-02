-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:14.624903+00:00
-- url     : https://prove2.me/submissions/0bba5cd2-c3b3-4b75-af1d-241d199fe6c8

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

def smallRowParametersB9T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6296042273129/8000000000000:ℚ),(3471634273129/8000000000000:ℚ),(185089/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (18788821/214145600:ℚ) (47317176501,48482713422)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68742632153096549/125000000000000000:ℚ) (4185419960400,4190617555048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (115159878404665771/250000000000000000:ℚ) (3233291323972,3238497361767), powerIntervalFromScaled (881799848440596209/1000000000000000000:ℚ) (8325777939177,8327951948762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697)⟩,⟨powerIntervalFromScaled (102449902872865771/250000000000000000:ℚ) (2726864580040,2731918241055), powerIntervalFromScaled (870895047125396209/1000000000000000000:ℚ) (8176227243832,8178573431396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/214145600:ℚ) (47317176501,48482713422), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (107120877007490771/250000000000000000:ℚ) (2909829181631,2914952177248), powerIntervalFromScaled (877530491169196209/1000000000000000000:ℚ) (8267125900083,8269367895394)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (2071358941/6424368000:ℚ) (828962523158,838398798584)⟩,⟨powerIntervalFromScaled (199178810918416113/250000000000000000:ℚ) (7181845551614,7185233921228), powerIntervalFromScaled (16981996403551247/20000000000000000:ℚ) (7879883949026,7882559745290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938)⟩,⟨powerIntervalFromScaled (185319899509566113/250000000000000000:ℚ) (6465663810286,6469682646176), powerIntervalFromScaled (15971689144829247/20000000000000000:ℚ) (7206402302050,7209767190153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (813059521/2141456000:ℚ) (1187706150692,1199264211635)⟩,⟨powerIntervalFromScaled (190157175592141113/250000000000000000:ℚ) (6712954023717,6716767333454), powerIntervalFromScaled (16343275107889247/20000000000000000:ℚ) (7451909754398,7455033402025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (828962523158,838398798584), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948)⟩,⟨powerIntervalFromScaled (809704152658218721/1000000000000000000:ℚ) (7353028682147,7356250898802), powerIntervalFromScaled (215459984696612687/250000000000000000:ℚ) (8052691333163,8055176814502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169)⟩,⟨powerIntervalFromScaled (749820984736118721/1000000000000000000:ℚ) (6574467759088,6578397795727), powerIntervalFromScaled (201677177835462687/250000000000000000:ℚ) (7313439177927,7316700329929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (813059521/2141456000:ℚ) (1187706150692,1199264211635), powerIntervalFromScaled (882523/2141456:ℚ) (1422450393479,1435115849965)⟩,⟨powerIntervalFromScaled (769617242356518721/1000000000000000000:ℚ) (6828816910813,6832529433704), powerIntervalFromScaled (206491394008262687/250000000000000000:ℚ) (7569113690927,7572118087478)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948), powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441)⟩,⟨powerIntervalFromScaled (163591221650018619/200000000000000000:ℚ) (7462437122353,7465550165388), powerIntervalFromScaled (869901198138996449/1000000000000000000:ℚ) (8162639701527,8165001340581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267)⟩,⟨powerIntervalFromScaled (150757124873498619/200000000000000000:ℚ) (6625164115867,6629051899032), powerIntervalFromScaled (810297765757796449/1000000000000000000:ℚ) (7360882170685,7364096627500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/2141456:ℚ) (1422450393479,1435115849965), powerIntervalFromScaled (951986479/2141456000:ℚ) (1680457658697,1694136338885)⟩,⟨powerIntervalFromScaled (154760769701138619/200000000000000000:ℚ) (6882994275246,6886658707103), powerIntervalFromScaled (830014851485396449/1000000000000000000:ℚ) (7623225539144,7626174004577)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1357980649461,1370360949706)⟩,⟨powerIntervalFromScaled (833817377447640109/1000000000000000000:ℚ) (7674149866372,7677045195922), powerIntervalFromScaled (861030142216877007/1000000000000000000:ℚ) (8041672293529,8044170069039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010)⟩,⟨powerIntervalFromScaled (767566688017240109/1000000000000000000:ℚ) (6802330437329,6806066248775), powerIntervalFromScaled (797110739472577007/1000000000000000000:ℚ) (7187039176642,7190422589992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (951986479/2141456000:ℚ) (1680457658697,1694136338885), powerIntervalFromScaled (1973436437/4282912000:ℚ) (1818296828772,1832440751193)⟩,⟨powerIntervalFromScaled (787609397298940109/1000000000000000000:ℚ) (7062594361008,7066095053129), powerIntervalFromScaled (817063185133977007/1000000000000000000:ℚ) (7450573889831,7453698881608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1357980649461,1370360949706), powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264)⟩,⟨powerIntervalFromScaled (208593651063629523/250000000000000000:ℚ) (7681621303626,7684508796727), powerIntervalFromScaled (107694712091077571/125000000000000000:ℚ) (8048850280516,8051340049835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566)⟩,⟨powerIntervalFromScaled (191521916981079523/250000000000000000:ℚ) (6783246363821,6786998864197), powerIntervalFromScaled (99442805192465071/125000000000000000:ℚ) (7166451312520,7169854341396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/4282912000:ℚ) (1818296828772,1832440751193), powerIntervalFromScaled (510724979/1070728000:ℚ) (1962083414728,1976661881782)⟩,⟨powerIntervalFromScaled (196524042875679523/250000000000000000:ℚ) (7042837721897,7046356747272), powerIntervalFromScaled (101940759849690071/125000000000000000:ℚ) (7430166008201,7433311492023)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551)⟩,⟨powerIntervalFromScaled (833750423189478621/1000000000000000000:ℚ) (7673252280222,7676148550512), powerIntervalFromScaled (26903397997783589/31250000000000000:ℚ) (8040020705285,8042520321655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116)⟩,⟨powerIntervalFromScaled (763472363532978621/1000000000000000000:ℚ) (6749541770406,6753323558441), powerIntervalFromScaled (24776274746677339/31250000000000000:ℚ) (7131028802331,7134465383568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/1070728000:ℚ) (1962083414728,1976661881782), powerIntervalFromScaled (422472679/856582400:ℚ) (2111858714745,2126838754737)⟩,⟨powerIntervalFromScaled (783387240070878621/1000000000000000000:ℚ) (7007513342331,7011064950316), powerIntervalFromScaled (12699951241343357/15625000000000000:ℚ) (7393974195220,7397155823750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594)⟩,⟨powerIntervalFromScaled (831945268911284417/1000000000000000000:ℚ) (7649064863498,7651986427762), powerIntervalFromScaled (859083740476762577/1000000000000000000:ℚ) (8015206630651,8017733846598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338)⟩,⟨powerIntervalFromScaled (759722318736884417/1000000000000000000:ℚ) (6701305218333,6705128504438), powerIntervalFromScaled (789007496488662577/1000000000000000000:ℚ) (7080863321816,7084346991162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (422472679/856582400:ℚ) (2111858714745,2126838754737), powerIntervalFromScaled (1090913437/2141456000:ℚ) (2267662918079,2283009333366)⟩,⟨powerIntervalFromScaled (779483444434084417/1000000000000000000:ℚ) (6956706027026,6960304053978), powerIntervalFromScaled (808876521510762577/1000000000000000000:ℚ) (7342083527342,7345316538716)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032)⟩,⟨powerIntervalFromScaled (81425836676471873/100000000000000000:ℚ) (7413348035562,7416510346753), powerIntervalFromScaled (86597203325503903/100000000000000000:ℚ) (8108991018703,8111413351003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590)⟩,⟨powerIntervalFromScaled (73828852020891873/100000000000000000:ℚ) (6427696940923,6431746151780), powerIntervalFromScaled (79393304550083903/100000000000000000:ℚ) (7145343190940,7148766243613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/2141456000:ℚ) (2267662918079,2283009333366), powerIntervalFromScaled (290094229/535364000:ℚ) (2597513630432,2613478525595)⟩,⟨powerIntervalFromScaled (75755909090841873/100000000000000000:ℚ) (6673529149796,6677376107698), powerIntervalFromScaled (81365475290873903/100000000000000000:ℚ) (7405344453375,7408514753555)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603)⟩,⟨powerIntervalFromScaled (200888155886469511/250000000000000000:ℚ) (7271799037823,7275100812709), powerIntervalFromScaled (213826166990415939/250000000000000000:ℚ) (7963899907820,7966483842773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688)⟩,⟨powerIntervalFromScaled (181008231059344511/250000000000000000:ℚ) (6247712214604,6251901043079), powerIntervalFromScaled (194870317289965939/250000000000000000:ℚ) (6956677748481,6960275801123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (290094229/535364000:ℚ) (2597513630432,2613478525595), powerIntervalFromScaled (245968079/428291200:ℚ) (2951937213648,2968354186118)⟩,⟨powerIntervalFromScaled (185641157548594511/250000000000000000:ℚ) (6481996715219,6486002386395), powerIntervalFromScaled (199681185172440939/250000000000000000:ℚ) (7208246332414,7211609452415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603), powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072)⟩,⟨powerIntervalFromScaled (49257953650911801/62500000000000000:ℚ) (7069359526532,7072853922796), powerIntervalFromScaled (839978829033515623/1000000000000000000:ℚ) (7756890728661,7759698699785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875)⟩,⟨powerIntervalFromScaled (44078877270893051/62500000000000000:ℚ) (6013179425461,6017539073276), powerIntervalFromScaled (760566002406515623/1000000000000000000:ℚ) (6712148002200,6715962003164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (245968079/428291200:ℚ) (2951937213648,2968354186118), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (45175110704743051/62500000000000000:ℚ) (6232243558078,6236444044361), powerIntervalFromScaled (779081953170115623/1000000000000000000:ℚ) (6951487254773,6955090019887)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (222454227119223787/500000000000000000:ℚ) (3073715400225,3078886539235), powerIntervalFromScaled (429916700490512769/500000000000000000:ℚ) (8025396694956,8027912590166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (388516906453212769/500000000000000000:ℚ) (6924883681074,6928510512998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (397283940152762769/500000000000000000:ℚ) (7153667070289,7157082237266)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8284600901249/10000000000000:ℚ) (7602434443452,7605404463880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9204235977821/10000000000000:ℚ) (8862245820689,8863771208885)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924)⟩,⟨powerIntervalFromScaled (165318606993329513/500000000000000000:ℚ) (1994700232286,1999287486547), powerIntervalFromScaled (918238845711696209/1000000000000000000:ℚ) (8831621303202,8833184989466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415)⟩,⟨powerIntervalFromScaled (209815611401379513/500000000000000000:ℚ) (2822677802923,2827769883407), powerIntervalFromScaled (993141530560796209/1000000000000000000:ℚ) (9900254720859,9900396138459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (1622140643/1070728000:ℚ) (24836847321810,24940236134352)⟩,⟨powerIntervalFromScaled (255444166795379513/500000000000000000:ℚ) (3759598813913,3764843154198), powerIntervalFromScaled (1120905822254496209/1000000000000000000:ℚ) (11805939285883,11808736412554)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924), powerIntervalFromScaled (978180511/642436800:ℚ) (25111290047668,25217086626530)⟩,⟨powerIntervalFromScaled (658664085818882697/1000000000000000000:ℚ) (5443298489083,5448017851321), powerIntervalFromScaled (496517920573597427/500000000000000000:ℚ) (9898720094231,9898863676473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429)⟩,⟨powerIntervalFromScaled (732940360751682697/1000000000000000000:ℚ) (6359985761325,6364088350012), powerIntervalFromScaled (529343100218547427/500000000000000000:ℚ) (10864884007457,10866170115691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1622140643/1070728000:ℚ) (24836847321810,24940236134352), powerIntervalFromScaled (845802061/535364000:ℚ) (27225562984466,27350361115737)⟩,⟨powerIntervalFromScaled (859611677009382697/1000000000000000000:ℚ) (8022382399325,8024901645211), powerIntervalFromScaled (603181645033947427/500000000000000000:ℚ) (13137526920569,13142643597939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (25111290047668,25217086626530), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (195713703481990771/250000000000000000:ℚ) (7000577072543,7004135048691), powerIntervalFromScaled (1141929602658269573/1000000000000000000:ℚ) (12129391880171,12132733574135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429), powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767)⟩,⟨powerIntervalFromScaled (211982191352815771/250000000000000000:ℚ) (7864058791539,7866751748413), powerIntervalFromScaled (1197056452755869573/1000000000000000000:ℚ) (12990362878040,12995213345950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/535364000:ℚ) (27225562984466,27350361115737), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471)⟩,⟨powerIntervalFromScaled (248570526901940771/250000000000000000:ℚ) (9916820820005,9916938849034), powerIntervalFromScaled (1366007097026269573/1000000000000000000:ℚ) (15740643429866,15750836392629)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808)⟩,⟨powerIntervalFromScaled (908057492113341411/1000000000000000000:ℚ) (8689344585374,8691084208021), powerIntervalFromScaled (161527714665521549/125000000000000000:ℚ) (14519269919949,14526997595397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163)⟩,⟨powerIntervalFromScaled (962678280107541411/1000000000000000000:ℚ) (9461028052668,9461774988962), powerIntervalFromScaled (166942164394959049/125000000000000000:ℚ) (15232542643692,15241692937273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471), powerIntervalFromScaled (45763277/26768200:ℚ) (32362830930309,32536848405766)⟩,⟨powerIntervalFromScaled (1130048122447941411/1000000000000000000:ℚ) (11946258551591,11949290385351), powerIntervalFromScaled (190891992489996549/125000000000000000:ℚ) (18512218596379,18528493831032)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31342910388148,31506836362380)⟩,⟨powerIntervalFromScaled (1098641663340895951/1000000000000000000:ℚ) (11466397759733,11468636866631), powerIntervalFromScaled (654412196685170529/500000000000000000:ℚ) (14791399971388,14799664627913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189)⟩,⟨powerIntervalFromScaled (1141542978465195951/1000000000000000000:ℚ) (12123419016547,12126750541796), powerIntervalFromScaled (672873240425620529/500000000000000000:ℚ) (15402205486153,15411701287635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45763277/26768200:ℚ) (32362830930309,32536848405766), powerIntervalFromScaled (3730525639/2141456000:ℚ) (33722775652857,33910478815472)⟩,⟨powerIntervalFromScaled (1331276532653395951/1000000000000000000:ℚ) (15161907985542,15170915230912), powerIntervalFromScaled (774594319339770529/500000000000000000:ℚ) (18902330409897,18919511609837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31342910388148,31506836362380), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510)⟩,⟨powerIntervalFromScaled (1164842820177190937/1000000000000000000:ℚ) (12485008416805,12488963047738), powerIntervalFromScaled (345498214292275219/250000000000000000:ℚ) (16009289951244,16020043728390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485)⟩,⟨powerIntervalFromScaled (1201404882347690937/1000000000000000000:ℚ) (13059057787667,13064032224901), powerIntervalFromScaled (353048401116650219/250000000000000000:ℚ) (16520682540873,16532521605474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3730525639/2141456000:ℚ) (33722775652857,33910478815472), powerIntervalFromScaled (1899994559/1070728000:ℚ) (35113191287997,35315148305458)⟩,⟨powerIntervalFromScaled (1402829346648090937/1000000000000000000:ℚ) (16361579449632,16373078403375), powerIntervalFromScaled (406956950565975219/250000000000000000:ℚ) (20313938162389,20334492130089)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510), powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287)⟩,⟨powerIntervalFromScaled (123127373266621549/100000000000000000:ℚ) (13533960166184,13539805615456), powerIntervalFromScaled (1455446190843161673/1000000000000000000:ℚ) (17261769561588,17275221371717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367)⟩,⟨powerIntervalFromScaled (126117446202881549/100000000000000000:ℚ) (14014643749276,14021395075174), powerIntervalFromScaled (1478595886451161673/1000000000000000000:ℚ) (17662566456250,17676909563174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1070728000:ℚ) (35113191287997,35315148305458), powerIntervalFromScaled (3869452597/2141456000:ℚ) (36534184838402,36750971620850)⟩,⟨powerIntervalFromScaled (147463120317711549/100000000000000000:ℚ) (17593721006712,17607910080822), powerIntervalFromScaled (1706772204799461673/1000000000000000000:ℚ) (21762556310410,21786717386554)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287), powerIntervalFromScaled (907578671/513949440:ℚ) (34741687179868,34939810430595)⟩,⟨powerIntervalFromScaled (1333308155022578687/1000000000000000000:ℚ) (15195575140977,15204650509995), powerIntervalFromScaled (1458187495371765943/1000000000000000000:ℚ) (17309080280149,17322636613564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266)⟩,⟨powerIntervalFromScaled (1356223715994078687/1000000000000000000:ℚ) (15576932613266,15586787028631), powerIntervalFromScaled (1477687445438865943/1000000000000000000:ℚ) (17646784250839,17661092013155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3869452597/2141456000:ℚ) (36534184838402,36750971620850), powerIntervalFromScaled (7808368673/4282912000:ℚ) (37256181338650,37480601363867)⟩,⟨powerIntervalFromScaled (1582055565602278687/1000000000000000000:ℚ) (19488439537429,19507003446662), powerIntervalFromScaled (1712266588698965943/1000000000000000000:ℚ) (21864532336776,21888952644595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (34741687179868,34939810430595), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335)⟩,⟨powerIntervalFromScaled (1367424315627858111/1000000000000000000:ℚ) (15764402861048,15774645160275), powerIntervalFromScaled (747186718215365417/500000000000000000:ℚ) (17937369221496,17952330972667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107)⟩,⟨powerIntervalFromScaled (1386725314975358111/1000000000000000000:ℚ) (16089092722930,16100014339530), powerIntervalFromScaled (755070262053965417/500000000000000000:ℚ) (18213310436727,18228899453662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7808368673/4282912000:ℚ) (37256181338650,37480601363867), powerIntervalFromScaled (984729019/535364000:ℚ) (37985861733777,38218061840664)⟩,⟨powerIntervalFromScaled (1618873731506058111/1000000000000000000:ℚ) (20151611570865,20171770359348), powerIntervalFromScaled (875605295231815417/500000000000000000:ℚ) (22591586333160,22617874407774)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335), powerIntervalFromScaled (23106247649/12848736000:ℚ) (36154565709457,36367365331151)⟩,⟨powerIntervalFromScaled (70079773508770491/50000000000000000:ℚ) (16340651218384,16352105598537), powerIntervalFromScaled (382655948533469103/250000000000000000:ℚ) (18573749270270,18590166624239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890)⟩,⟨powerIntervalFromScaled (70860015316865491/50000000000000000:ℚ) (16605945881662,16617968114752), powerIntervalFromScaled (385643669376944103/250000000000000000:ℚ) (18785062804131,18801970449475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (984729019/535364000:ℚ) (37985861733777,38218061840664), powerIntervalFromScaled (7947295631/4282912000:ℚ) (38723238965046,38963366934558)⟩,⟨powerIntervalFromScaled (82787576781165491/50000000000000000:ℚ) (20822766255477,20844570906191), powerIntervalFromScaled (447555988618644103/250000000000000000:ℚ) (23327342009056,23355554284299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (36154565709457,36367365331151), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377)⟩,⟨powerIntervalFromScaled (358955179264783271/250000000000000000:ℚ) (16924248915856,16936960454514), powerIntervalFromScaled (1566937574326934767/1000000000000000000:ℚ) (19218148997107,19236072075859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580)⟩,⟨powerIntervalFromScaled (361911894647283271/250000000000000000:ℚ) (17127399018586,17140554977644), powerIntervalFromScaled (1574988688547234767/1000000000000000000:ℚ) (19361945898581,19380209232625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7947295631/4282912000:ℚ) (38723238965046,38963366934558), powerIntervalFromScaled (801675911/428291200:ℚ) (39468325881615,39716530431274)⟩,⟨powerIntervalFromScaled (423172010654508271/250000000000000000:ℚ) (21501835212896,21525336629634), powerIntervalFromScaled (1829305651416634767/1000000000000000000:ℚ) (24071730396630,24101923238565)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37598099790134,37826157323709)⟩,⟨powerIntervalFromScaled (735049587166025261/500000000000000000:ℚ) (17515126784444,17529140485176), powerIntervalFromScaled (1603313804588775177/1000000000000000000:ℚ) (19870499005724,19889977867081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355)⟩,⟨powerIntervalFromScaled (739033020953875261/500000000000000000:ℚ) (17653361012989,17667683501661), powerIntervalFromScaled (1607381363953375177/1000000000000000000:ℚ) (19943866157446,19963521926622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/428291200:ℚ) (39468325881615,39716530431274), powerIntervalFromScaled (8086222589/4282912000:ℚ) (40221135241992,40477566020475)⟩,⟨powerIntervalFromScaled (864841168678125261/500000000000000000:ℚ) (22188751872882,22214000879500), powerIntervalFromScaled (1868454674265375177/1000000000000000000:ℚ) (24824684279857,24856913985736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37598099790134,37826157323709), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (752214989506587231/500000000000000000:ℚ) (18113217661667,18128578453232), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (754227313702337231/500000000000000000:ℚ) (18183742599421,18199264115531), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8086222589/4282912000:ℚ) (40221135241992,40477566020475), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (883366762099487231/500000000000000000:ℚ) (22883451380207,22910498719929), powerIntervalFromScaled (381534007500131943/200000000000000000:ℚ) (25586138106851,25620460904143)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (1663145097/4282912000:ℚ) (1248016062986,1259877341116)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63511221031259049/125000000000000000:ℚ) (3729638006884,3734883134604)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798)⟩,⟨powerIntervalFromScaled (68916544570340771/250000000000000000:ℚ) (1530561660481,1534660596425), powerIntervalFromScaled (284757770012847427/500000000000000000:ℚ) (4404172194930,4409321349071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218)⟩,⟨powerIntervalFromScaled (90501270034840771/250000000000000000:ℚ) (2276221453588,2281026979638), powerIntervalFromScaled (319421104110297427/500000000000000000:ℚ) (5206336487919,5211180890354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1663145097/4282912000:ℚ) (1248016062986,1259877341116), powerIntervalFromScaled (4253796047/8565824000:ℚ) (2143959298626,2159018984722)⟩,⟨powerIntervalFromScaled (77800977672240771/250000000000000000:ℚ) (1826243845660,1830673840717), powerIntervalFromScaled (300952786097797427/500000000000000000:ℚ) (4773713864180,4778746399392)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798), powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045)⟩,⟨powerIntervalFromScaled (209054668202579513/500000000000000000:ℚ) (2807778624285,2812865038908), powerIntervalFromScaled (139951719190110317/250000000000000000:ℚ) (4295237594433,4300412855270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992)⟩,⟨powerIntervalFromScaled (255934991005229513/500000000000000000:ℚ) (3770125907171,3775369889874), powerIntervalFromScaled (161479510896960317/250000000000000000:ℚ) (5290545307003,5295346998114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/8565824000:ℚ) (2143959298626,2159018984722), powerIntervalFromScaled (9435097947/17131648000:ℚ) (2692055413222,2708161267447)⟩,⟨powerIntervalFromScaled (227000991032479513/500000000000000000:ℚ) (3165651580885,3170844229640), powerIntervalFromScaled (148817628749360317/250000000000000000:ℚ) (4697255910848,4702316026226)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045), powerIntervalFromScaled (919405471/1511616000:ℚ) (3349225027603,3365919087334)⟩,⟨powerIntervalFromScaled (471239468519594803/1000000000000000000:ℚ) (3342234631068,3347458011507), powerIntervalFromScaled (542187147765942527/1000000000000000000:ℚ) (4099738608615,4104950782845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2378100261422,2393676621222)⟩,⟨powerIntervalFromScaled (568463715130794803/1000000000000000000:ℚ) (4392329092090,4397481272174), powerIntervalFromScaled (635795731625742527/1000000000000000000:ℚ) (5170211348004,5175073480611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9435097947/17131648000:ℚ) (2692055413222,2708161267447), powerIntervalFromScaled (1164570691/2015488000:ℚ) (2991771399867,3008226618264)⟩,⟨powerIntervalFromScaled (507008715426594803/1000000000000000000:ℚ) (3718084638653,3723329978552), powerIntervalFromScaled (578039650768442527/1000000000000000000:ℚ) (4500517801326,4505640663840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3349225027603,3365919087334), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (238737611465897831/500000000000000000:ℚ) (3406850296701,3412081561461), powerIntervalFromScaled (547339706058996209/1000000000000000000:ℚ) (4156612911489,4161815689373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2378100261422,2393676621222), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (644452182677096209/1000000000000000000:ℚ) (5273065477984,5277876193001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1164570691/2015488000:ℚ) (2991771399867,3008226618264), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (256457922057897831/500000000000000000:ℚ) (3781351768144,3786595323387), powerIntervalFromScaled (583085068832596209/1000000000000000000:ℚ) (4557851746015,4562957564196)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (1328349673/2055797760:ℚ) (3825872160988,3842617303047)⟩,⟨powerIntervalFromScaled (124073348306841113/250000000000000000:ℚ) (3604178562704,3609423230644), powerIntervalFromScaled (266252588469282809/500000000000000000:ℚ) (3993535492405,3998762191085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (23072707051/41115955200:ℚ) (2805394680362,2821649642522)⟩,⟨powerIntervalFromScaled (149597539819966113/250000000000000000:ℚ) (4733156397055,4738203781310), powerIntervalFromScaled (316475692387482809/500000000000000000:ℚ) (5136554329518,5141432657508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (42377921053/68526592000:ℚ) (3473898541517,3490634085423)⟩,⟨powerIntervalFromScaled (132872928747441113/250000000000000000:ℚ) (3982469282231,3987697264665), powerIntervalFromScaled (283968712088232809/500000000000000000:ℚ) (4386407032494,4391560708627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1328349673/2055797760:ℚ) (3825872160988,3842617303047), powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158)⟩,⟨powerIntervalFromScaled (124059582444041529/250000000000000000:ℚ) (3603596101772,3608840753230), powerIntervalFromScaled (10643223345217247/20000000000000000:ℚ) (3989778097215,3995005236683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23072707051/41115955200:ℚ) (2805394680362,2821649642522), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886)⟩,⟨powerIntervalFromScaled (149967726300841529/250000000000000000:ℚ) (4750226600947,4755267795483), powerIntervalFromScaled (12684178306469247/20000000000000000:ℚ) (5151426129124,5156297339579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42377921053/68526592000:ℚ) (3473898541517,3490634085423), powerIntervalFromScaled (21652713453/34263296000:ℚ) (3643367827352,3660127271086)⟩,⟨powerIntervalFromScaled (132785458595841529/250000000000000000:ℚ) (3978651096162,3983879511371), powerIntervalFromScaled (11347170584159247/20000000000000000:ℚ) (4379895942660,4385051250498)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763)⟩,⟨powerIntervalFromScaled (495173439176718721/1000000000000000000:ℚ) (3592337500171,3597581806655), powerIntervalFromScaled (265403001560701351/500000000000000000:ℚ) (3974987308200,3980216133777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578)⟩,⟨powerIntervalFromScaled (600296748295218721/1000000000000000000:ℚ) (4755139332995,4760178729950), powerIntervalFromScaled (317205484648851351/500000000000000000:ℚ) (5153816915024,5158686975556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21652713453/34263296000:ℚ) (3643367827352,3660127271086), powerIntervalFromScaled (44232932759/68526592000:ℚ) (3817249290515,3833996014069)⟩,⟨powerIntervalFromScaled (529729225946118721/1000000000000000000:ℚ) (3963247227873,3968477335979), powerIntervalFromScaled (282857851761101351/500000000000000000:ℚ) (4361434871161,4366594730377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767)⟩,⟨powerIntervalFromScaled (61637651644610109/125000000000000000:ℚ) (3570460487254,3575703979491), powerIntervalFromScaled (132110601310962687/250000000000000000:ℚ) (3949231334034,3954462908388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674)⟩,⟨powerIntervalFromScaled (74958708358272609/125000000000000000:ℚ) (4747905572032,4752947613321), powerIntervalFromScaled (158389927331312687/250000000000000000:ℚ) (5143746810342,5148621703710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44232932759/68526592000:ℚ) (3817249290515,3833996014069), powerIntervalFromScaled (11290109653/17131648000:ℚ) (3995561672067,4012257968751)⟩,⟨powerIntervalFromScaled (65907000944810109/125000000000000000:ℚ) (3936323035061,3941555897107), powerIntervalFromScaled (140752815512687687/250000000000000000:ℚ) (4331097312456,4336264409075)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441)⟩,⟨powerIntervalFromScaled (98004854170018619/200000000000000000:ℚ) (3538053831218,3543295765915), powerIntervalFromScaled (525073235366620011/1000000000000000000:ℚ) (3912608577894,3917843648302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386)⟩,⟨powerIntervalFromScaled (119598356151118619/200000000000000000:ℚ) (4728567134822,4733616168217), powerIntervalFromScaled (631657454622720011/1000000000000000000:ℚ) (5121266138086,5126151718967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/17131648000:ℚ) (3995561672067,4012257968751), powerIntervalFromScaled (9217588893/13705318400:ℚ) (4178323401241,4194930492124)⟩,⟨powerIntervalFromScaled (104744886636358619/200000000000000000:ℚ) (3897977158768,3903213489621), powerIntervalFromScaled (559247670271720011/1000000000000000000:ℚ) (4288989196839,4294165836723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412)⟩,⟨powerIntervalFromScaled (121486341208384051/250000000000000000:ℚ) (3495237472561,3500476700154), powerIntervalFromScaled (520701503186396449/1000000000000000000:ℚ) (3865247775683,3870486642323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267)⟩,⟨powerIntervalFromScaled (148816339162009051/250000000000000000:ℚ) (4697196620184,4702256756265), powerIntervalFromScaled (628706687130296449/1000000000000000000:ℚ) (5086455383040,5091357235726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9217588893/13705318400:ℚ) (4178323401241,4194930492124), powerIntervalFromScaled (23507725159/34263296000:ℚ) (4365552606874,4382030654754)⟩,⟨powerIntervalFromScaled (129784224624834051/250000000000000000:ℚ) (3848341750955,3853581772978), powerIntervalFromScaled (554427550709196449/1000000000000000000:ℚ) (4235249110115,4240437073269)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309)⟩,⟨powerIntervalFromScaled (480867387887340109/1000000000000000000:ℚ) (3442162815457,3447397648834), powerIntervalFromScaled (515330374154377007/1000000000000000000:ℚ) (3807308275974,3812550661242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536)⟩,⟨powerIntervalFromScaled (591492814164640109/1000000000000000000:ℚ) (4653897480911,4658972450831), powerIntervalFromScaled (624710058558477007/1000000000000000000:ℚ) (5039425270522,5044348567469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23507725159/34263296000:ℚ) (4365552606874,4382030654754), powerIntervalFromScaled (47942956171/68526592000:ℚ) (4557267128209,4573575251138)⟩,⟨powerIntervalFromScaled (513495947304440109/1000000000000000000:ℚ) (3787582870587,3792826168057), powerIntervalFromScaled (548553690316277007/1000000000000000000:ℚ) (4170048664999,4175249060668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069)⟩,⟨powerIntervalFromScaled (118698345143504523/250000000000000000:ℚ) (3379013184589,3384241268787), powerIntervalFromScaled (63620397280352571/125000000000000000:ℚ) (3738980468392,3744225387238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615)⟩,⟨powerIntervalFromScaled (146669183204854523/250000000000000000:ℚ) (4598804225302,4603897239313), powerIntervalFromScaled (77458799807215071/125000000000000000:ℚ) (4980316963780,4985266324995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47942956171/68526592000:ℚ) (4557267128209,4573575251138), powerIntervalFromScaled (6108807753/8565824000:ℚ) (4753484525101,4769580809483)⟩,⟨powerIntervalFromScaled (126701069683154523/250000000000000000:ℚ) (3715901057794,3721146432052), powerIntervalFromScaled (67703631106727571/125000000000000000:ℚ) (4093593032550,4098806155088)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186)⟩,⟨powerIntervalFromScaled (447956965925978621/1000000000000000000:ℚ) (3104441360143,3109620118248), powerIntervalFromScaled (512660591891462577/1000000000000000000:ℚ) (3778611028902,3783854692894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970)⟩,⟨powerIntervalFromScaled (562211857547578621/1000000000000000000:ℚ) (4322142568492,4327311743606), powerIntervalFromScaled (624647895517462577/1000000000000000000:ℚ) (5038694852527,5043618477607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6108807753/8565824000:ℚ) (4753484525101,4769580809483), powerIntervalFromScaled (5072547373/6852659200:ℚ) (5159496845459,5175039648481)⟩,⟨powerIntervalFromScaled (478567150696478621/1000000000000000000:ℚ) (3418204829980,3423437298844), powerIntervalFromScaled (544713940475162577/1000000000000000000:ℚ) (4127598831863,4132806542726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436)⟩,⟨powerIntervalFromScaled (43006670092431873/100000000000000000:ℚ) (2925503178177,2930631335787), powerIntervalFromScaled (49380969660553903/100000000000000000:ℚ) (3577935412271,3583179204144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323)⟩,⟨powerIntervalFromScaled (54649784363561873/100000000000000000:ℚ) (4147303596118,4152507988306), powerIntervalFromScaled (60821291863303903/100000000000000000:ℚ) (4846753248650,4851757807367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/6852659200:ℚ) (5159496845459,5175039648481), powerIntervalFromScaled (13145121359/17131648000:ℚ) (5583724813516,5598534411332)⟩,⟨powerIntervalFromScaled (45905350233471873/100000000000000000:ℚ) (3217088349496,3222291365258), powerIntervalFromScaled (52447136017073903/100000000000000000:ℚ) (3906077485321,3911313128009)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436), powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365)⟩,⟨powerIntervalFromScaled (91081414467419511/250000000000000000:ℚ) (2297506614960,2302326543060), powerIntervalFromScaled (486857684248315623/1000000000000000000:ℚ) (3504799913786,3510039810473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747)⟩,⟨powerIntervalFromScaled (121127589407869511/250000000000000000:ℚ) (3480213083085,3485451184064), powerIntervalFromScaled (603481453349115623/1000000000000000000:ℚ) (4791930050085,4796955755945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13145121359/17131648000:ℚ) (5583724813516,5598534411332), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285)⟩,⟨powerIntervalFromScaled (97346954219419511/250000000000000000:ℚ) (2531292548212,2536252700906), powerIntervalFromScaled (515903193183315623/1000000000000000000:ℚ) (3813474318078,3818716388288)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226912874778512769/500000000000000000:ℚ) (3163861801667,3169054068362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (287145321391312769/500000000000000000:ℚ) (4458063327106,4463198140824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239477529554212769/500000000000000000:ℚ) (3422241389082,3427474273047)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (896052074729/2500000000000:ℚ) (2243467772016,2248250580816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (5373168509/4282912000:ℚ) (16432209683291,16469517696233)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5192617696233/10000000000000:ℚ) (3849690167808,3854930101555)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (727018706670415623/1000000000000000000:ℚ) (6285276559920,6289436851641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916), powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512)⟩,⟨powerIntervalFromScaled (224128256099978621/1000000000000000000:ℚ) (1132191063078,1135710913834), powerIntervalFromScaled (616821595186115623/1000000000000000000:ℚ) (4947001274633,4951964887117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5373168509/4282912000:ℚ) (16432209683291,16469517696233), powerIntervalFromScaled (11673842871/8565824000:ℚ) (19698533058672,19759608364004)⟩,⟨powerIntervalFromScaled (383912083873678621/1000000000000000000:ℚ) (2479609437719,2484541346181), powerIntervalFromScaled (794856510935315623/1000000000000000000:ℚ) (7157452565653,7160864141849)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722)⟩,⟨powerIntervalFromScaled (118072950267018619/200000000000000000:ℚ) (4640974640267,4646053926471), powerIntervalFromScaled (101490107355865071/125000000000000000:ℚ) (7382369068449,7385562233667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624)⟩,⟨powerIntervalFromScaled (96195117858058619/200000000000000000:ℚ) (3443291071982,3448526010839), powerIntervalFromScaled (88502201792140071/125000000000000000:ℚ) (6047432526742,6051768027049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11673842871/8565824000:ℚ) (19698533058672,19759608364004), powerIntervalFromScaled (4855038319/3426329600:ℚ) (21452905378045,21527805077188)⟩,⟨powerIntervalFromScaled (131538157652278619/200000000000000000:ℚ) (5431586145996,5436312039100), powerIntervalFromScaled (111844533674190071/125000000000000000:ℚ) (8504565387324,8506528546691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (172071596633091113/250000000000000000:ℚ) (5803515914932,5808017254819), powerIntervalFromScaled (232083442975437687/250000000000000000:ℚ) (8973403287274,8974788403818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (146296234714266113/250000000000000000:ℚ) (4581780713612,4586879113535), powerIntervalFromScaled (207935615885187687/250000000000000000:ℚ) (7646348953122,7649273350755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4855038319/3426329600:ℚ) (21452905378045,21527805077188), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (192616415334141113/250000000000000000:ℚ) (6839785149544,6843487985622), powerIntervalFromScaled (256813257133862687/250000000000000000:ℚ) (10398850945640,10399431300535)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038)⟩,⟨powerIntervalFromScaled (410437643177397831/500000000000000000:ℚ) (7501262111350,7504335862073), powerIntervalFromScaled (953096135023096209/1000000000000000000:ℚ) (9324168028739,9325097772912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590)⟩,⟨powerIntervalFromScaled (362532564260897831/500000000000000000:ℚ) (6260690467253,6264869472714), powerIntervalFromScaled (860546614278296209/1000000000000000000:ℚ) (8035095102342,8037600205921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3019582397/2015488000:ℚ) (24237677541929,24335858414720)⟩,⟨powerIntervalFromScaled (459487547955147831/500000000000000000:ℚ) (8841937895159,8843488696668), powerIntervalFromScaled (1060468050291296209/1000000000000000000:ℚ) (10891492623570,10892819901482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038), powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110)⟩,⟨powerIntervalFromScaled (869755648049594803/1000000000000000000:ℚ) (8160650388384,8163014286947), powerIntervalFromScaled (1007137322301642527/1000000000000000000:ℚ) (10103983780402,10104132928977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885)⟩,⟨powerIntervalFromScaled (777971259211094803/1000000000000000000:ℚ) (6937056330537,6940672168549), powerIntervalFromScaled (918888892279142527/1000000000000000000:ℚ) (8840729784977,8842282096223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3019582397/2015488000:ℚ) (24237677541929,24335858414720), powerIntervalFromScaled (26130203301/17131648000:ℚ) (25207082640961,25313722896900)⟩,⟨powerIntervalFromScaled (976219131445894803/1000000000000000000:ℚ) (9655491785983,9655974135698), powerIntervalFromScaled (1123237481780642527/1000000000000000000:ℚ) (11841677187119,11844533866187)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180)⟩,⟨powerIntervalFromScaled (469140837387563413/500000000000000000:ℚ) (9113810790239,9115015926088), powerIntervalFromScaled (253693206319510317/250000000000000000:ℚ) (10215596974329,10215907915925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23651708484791,23744862132257)⟩,⟨powerIntervalFromScaled (425389212873313413/500000000000000000:ℚ) (7902585326283,7905236426479), powerIntervalFromScaled (232193164521435317/250000000000000000:ℚ) (8979583428288,8980960688270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26130203301/17131648000:ℚ) (25207082640961,25313722896900), powerIntervalFromScaled (105448319057/68526592000:ℚ) (25699540286989,25810544113137)⟩,⟨powerIntervalFromScaled (526689706956613413/500000000000000000:ℚ) (10785757634071,10786921866662), powerIntervalFromScaled (283835214043435317/250000000000000000:ℚ) (12027729724108,12030898914604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681)⟩,⟨powerIntervalFromScaled (962681690026113803/1000000000000000000:ℚ) (9461076867083,9461823737668), powerIntervalFromScaled (520342794397350169/500000000000000000:ℚ) (10597222649301,10598099842579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23651708484791,23744862132257), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771)⟩,⟨powerIntervalFromScaled (877415222639413803/1000000000000000000:ℚ) (8265544154490,8267787975078), powerIntervalFromScaled (478499540501850169/500000000000000000:ℚ) (9379837620783,9380693348020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105448319057/68526592000:ℚ) (25699540286989,25810544113137), powerIntervalFromScaled (10637582491/6852659200:ℚ) (26197179605936,26312637077285)⟩,⟨powerIntervalFromScaled (1082198402859213803/1000000000000000000:ℚ) (11217625291759,11219464651849), powerIntervalFromScaled (582895435177550169/500000000000000000:ℚ) (12499791344335,12503771771313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439)⟩,⟨powerIntervalFromScaled (986881943726195751/1000000000000000000:ℚ) (9809493287393,9809762143229), powerIntervalFromScaled (42656221392995339/40000000000000000:ℚ) (10980304556558,10981769918316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24608422263500,24709817681290)⟩,⟨powerIntervalFromScaled (903916634333895751/1000000000000000000:ℚ) (8631686821939,8633496801971), powerIntervalFromScaled (39403930776399339/40000000000000000:ℚ) (9783678759122,9783983643386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/6852659200:ℚ) (26197179605936,26312637077285), powerIntervalFromScaled (107303330763/68526592000:ℚ) (26700009226860,26820011030863)⟩,⟨powerIntervalFromScaled (1110885726207595751/1000000000000000000:ℚ) (11652743814924,11655287419898), powerIntervalFromScaled (47844704174691339/40000000000000000:ℚ) (12975546161141,12980369958256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428)⟩,⟨powerIntervalFromScaled (505439967988029513/500000000000000000:ℚ) (10158644159068,10158872323670), powerIntervalFromScaled (1091929940525386741/1000000000000000000:ℚ) (11364649224035,11366723891599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24608422263500,24709817681290), powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940)⟩,⟨powerIntervalFromScaled (465140167579829513/500000000000000000:ℚ) (9000823821224,9002174033034), powerIntervalFromScaled (1013067685076586741/1000000000000000000:ℚ) (10190638595168,10190913205478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107303330763/68526592000:ℚ) (26700009226860,26820011030863), powerIntervalFromScaled (13528854577/8565824000:ℚ) (27208037718091,27332675151150)⟩,⟨powerIntervalFromScaled (569719515747829513/500000000000000000:ℚ) (12090931768918,12094208058806), powerIntervalFromScaled (1226318492097586741/1000000000000000000:ℚ) (13454807669627,13460506269006)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517)⟩,⟨powerIntervalFromScaled (1034673228182337611/1000000000000000000:ℚ) (10508287462440,10509030913117), powerIntervalFromScaled (558628075322947427/500000000000000000:ℚ) (11750067723078,11752772057328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217)⟩,⟨powerIntervalFromScaled (956504059060437611/1000000000000000000:ℚ) (9372771134478,9373636283254), powerIntervalFromScaled (520452427807947427/500000000000000000:ℚ) (10600470481113,10601352578791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13528854577/8565824000:ℚ) (27208037718091,27332675151150), powerIntervalFromScaled (109158342469/68526592000:ℚ) (27721273588172,27850638552183)⟩,⟨powerIntervalFromScaled (1167856026302437611/1000000000000000000:ℚ) (12532012196426,12536048934990), powerIntervalFromScaled (628195516856247427/500000000000000000:ℚ) (13937393715769,13943997848352)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292)⟩,⟨powerIntervalFromScaled (267466152518748589/250000000000000000:ℚ) (11032148634912,11033695078392), powerIntervalFromScaled (559284252346871373/500000000000000000:ℚ) (11770148560825,11772886202045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217), powerIntervalFromScaled (126838423313/82231910400:ℚ) (25833360017747,25945557141018)⟩,⟨powerIntervalFromScaled (248547691661198589/250000000000000000:ℚ) (9915493835392,9915613739354), powerIntervalFromScaled (521748738983171373/500000000000000000:ℚ) (10638896582840,10639836813813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109158342469/68526592000:ℚ) (27721273588172,27850638552183), powerIntervalFromScaled (219244190791/137053184000:ℚ) (27979846933083,28111610314061)⟩,⟨powerIntervalFromScaled (301934911322173589/250000000000000000:ℚ) (13159334422113,13164490748847), powerIntervalFromScaled (630051397635321373/500000000000000000:ℚ) (13997325257858,14004043531796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215)⟩,⟨powerIntervalFromScaled (540872455359761281/500000000000000000:ℚ) (11210788541193,11212617025999), powerIntervalFromScaled (1130939734739049667/1000000000000000000:ℚ) (11959971036897,11963025933853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126838423313/82231910400:ℚ) (25833360017747,25945557141018), powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064)⟩,⟨powerIntervalFromScaled (503671559169161281/500000000000000000:ℚ) (10106987009215,10107140488251), powerIntervalFromScaled (1057165531723949667/1000000000000000000:ℚ) (10842191738877,10843442810498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219244190791/137053184000:ℚ) (27979846933083,28111610314061), powerIntervalFromScaled (55042924161/34263296000:ℚ) (28239725286789,28373910285724)⟩,⟨powerIntervalFromScaled (610995904935961281/500000000000000000:ℚ) (13385814212592,13391385352788), powerIntervalFromScaled (1274890952889949667/1000000000000000000:ℚ) (14236896564568,14244074757804)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215), powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504)⟩,⟨powerIntervalFromScaled (1093572946587953307/1000000000000000000:ℚ) (11389530702089,11391645461652), powerIntervalFromScaled (114325973138918327/100000000000000000:ℚ) (12149947737694,12153324459827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26332399537310,26449074725370)⟩,⟨powerIntervalFromScaled (1020459492099753307/1000000000000000000:ℚ) (10298971276424,10299404214441), powerIntervalFromScaled (107079892987578327/100000000000000000:ℚ) (11046165158394,11047733582927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55042924161/34263296000:ℚ) (28239725286789,28373910285724), powerIntervalFromScaled (13005835441/8061952000:ℚ) (28500909696454,28637539589066)⟩,⟨powerIntervalFromScaled (1236208897100353307/1000000000000000000:ℚ) (13612936024942,13618928655972), powerIntervalFromScaled (128964541624538327/100000000000000000:ℚ) (14477184200511,14484829477937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380)⟩,⟨powerIntervalFromScaled (1105348431883308739/1000000000000000000:ℚ) (11568353812846,11570758988860), powerIntervalFromScaled (1155528187867713289/1000000000000000000:ℚ) (12340056695652,12343759717525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26332399537310,26449074725370), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925)⟩,⟨powerIntervalFromScaled (1033539623039708739/1000000000000000000:ℚ) (10491545372847,10492263766449), powerIntervalFromScaled (1084397387922213289/1000000000000000000:ℚ) (11250795183806,11252687392030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13005835441/8061952000:ℚ) (28500909696454,28637539589066), powerIntervalFromScaled (4440534167/2741063680:ℚ) (28763401205670,28902499342211)⟩,⟨powerIntervalFromScaled (1250390638954108739/1000000000000000000:ℚ) (13840679169804,13847099884443), powerIntervalFromScaled (1304365897550813289/1000000000000000000:ℚ) (14718166943475,14726286383295)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092)⟩,⟨powerIntervalFromScaled (1117071084060206387/1000000000000000000:ℚ) (11747236809736,11749936452449), powerIntervalFromScaled (1167744800889032937/1000000000000000000:ℚ) (12530276181606,12534309883159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26836631677693,26957875782717)⟩,⟨powerIntervalFromScaled (1046583249422906387/1000000000000000000:ℚ) (10684688398480,10685698164996), powerIntervalFromScaled (1097960624751532937/1000000000000000000:ℚ) (11456060420695,11458282761977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4440534167/2741063680:ℚ) (28763401205670,28902499342211), powerIntervalFromScaled (222954214203/137053184000:ℚ) (29027200854494,29168790659533)⟩,⟨powerIntervalFromScaled (1264536770591306387/1000000000000000000:ℚ) (14069023184895,14075878491443), powerIntervalFromScaled (1319052112433132937/1000000000000000000:ℚ) (14959823795294,14968424389105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092), powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932)⟩,⟨powerIntervalFromScaled (1128740623753582697/1000000000000000000:ℚ) (11926158864727,11929156933242), powerIntervalFromScaled (1179909270580131223/1000000000000000000:ℚ) (12720584699596,12724953366409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26836631677693,26957875782717), powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769)⟩,⟨powerIntervalFromScaled (1059590112597682697/1000000000000000000:ℚ) (10878379713830,10879686691416), powerIntervalFromScaled (1111488362563831223/1000000000000000000:ℚ) (11661939730475,11664498472843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (222954214203/137053184000:ℚ) (29027200854494,29168790659533), powerIntervalFromScaled (27985215007/17131648000:ℚ) (29292309679466,29436414651689)⟩,⟨powerIntervalFromScaled (1278647030277782697/1000000000000000000:ℚ) (14297947829416,14305244151823), powerIntervalFromScaled (1333703779855831223/1000000000000000000:ℚ) (15202133976405,15211222629289)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932), powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263)⟩,⟨powerIntervalFromScaled (228071354941762051/200000000000000000:ℚ) (12105099380356,12108399742932), powerIntervalFromScaled (1192021300405469573/1000000000000000000:ℚ) (12910960981883,12915668805446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27346064990995,27471969473169)⟩,⟨powerIntervalFromScaled (214511991385362051/200000000000000000:ℚ) (11072598932622,11074208880386), powerIntervalFromScaled (1124980326796069573/1000000000000000000:ℚ) (11868412223362,11871313553592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/17131648000:ℚ) (29292309679466,29436414651689), powerIntervalFromScaled (224809225909/137053184000:ℚ) (29558728713641,29705372425647)⟩,⟨powerIntervalFromScaled (258544231863502051/200000000000000000:ℚ) (14527433078664,14535176756661), powerIntervalFromScaled (1348320622043869573/1000000000000000000:ℚ) (15445076920622,15454660451236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535)⟩,⟨powerIntervalFromScaled (230383852742881309/200000000000000000:ℚ) (12284037984814,12287644419175), powerIntervalFromScaled (1204080597094492597/1000000000000000000:ℚ) (13101383984169,13106435062162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27346064990995,27471969473169), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096)⟩,⟨powerIntervalFromScaled (217098505944301309/200000000000000000:ℚ) (11267325914861,11269244512984), powerIntervalFromScaled (1138436246050592597/1000000000000000000:ℚ) (12075457251678,12078707275383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (224809225909/137053184000:ℚ) (29558728713641,29705372425647), powerIntervalFromScaled (112868365881/68526592000:ℚ) (29826458986613,29975665084710)⟩,⟨powerIntervalFromScaled (261351780397221309/200000000000000000:ℚ) (14757459118880,14765656408117), powerIntervalFromScaled (1362902364411992597/1000000000000000000:ℚ) (15688632270116,15698717410801)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306)⟩,⟨powerIntervalFromScaled (1163427820536498087/1000000000000000000:ℚ) (12462954527217,12466870720873), powerIntervalFromScaled (1216086870571104853/1000000000000000000:ℚ) (13291832881006,13297231217576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857)⟩,⟨powerIntervalFromScaled (1098387581176298087/1000000000000000000:ℚ) (11462540760185,11464773610049), powerIntervalFromScaled (1151855852026204853/1000000000000000000:ℚ) (12283054403456,12286659145182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112868365881/68526592000:ℚ) (29826458986613,29975665084710), powerIntervalFromScaled (45332847523/27410636800:ℚ) (30095501524539,30247293728547)⟩,⟨powerIntervalFromScaled (1320760005465798087/1000000000000000000:ℚ) (14988006342282,14996663414473), powerIntervalFromScaled (1377448735495204853/1000000000000000000:ℚ) (15932779870608,15943373267488)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268)⟩,⟨powerIntervalFromScaled (5874410889280019/5000000000000000:ℚ) (12641829073079,12646058623641), powerIntervalFromScaled (1228039833886128529/1000000000000000000:ℚ) (13482287061383,13488036567439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857), powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910)⟩,⟨powerIntervalFromScaled (5556224321537519/5000000000000000:ℚ) (11658223801529,11660776425859), powerIntervalFromScaled (1165238879450328529/1000000000000000000:ℚ) (12491183496298,12495148899635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45332847523/27410636800:ℚ) (30095501524539,30247293728547), powerIntervalFromScaled (56897935867/34263296000:ℚ) (30365857350169,30520259453219)⟩,⟨powerIntervalFromScaled (6673621098916019/5000000000000000:ℚ) (15219055342317,15228178285383), powerIntervalFromScaled (1391959466881228529/1000000000000000000:ℚ) (16177499766730,16188607979829)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130)⟩,⟨powerIntervalFromScaled (47714296134702001/40000000000000000:ℚ) (12924135381417,12928866824410), powerIntervalFromScaled (1227497215037265429/1000000000000000000:ℚ) (13473622837413,13479356283995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910), powerIntervalFromScaled (1321252066751/822319104000:ℚ) (28250114122575,28384396157332)⟩,⟨powerIntervalFromScaled (45225578682118001/40000000000000000:ℚ) (11955352543238,11958399669782), powerIntervalFromScaled (1165417573757465429/1000000000000000000:ℚ) (12493969885457,12497940151068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56897935867/34263296000:ℚ) (30365857350169,30520259453219), powerIntervalFromScaled (456110992789/274106368000:ℚ) (30501528064555,30657244062407)⟩,⟨powerIntervalFromScaled (54209065196362001/40000000000000000:ℚ) (15560277868642,15570097980106), powerIntervalFromScaled (1392702364264965429/1000000000000000000:ℚ) (16190059881558,16201194660822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259)⟩,⟨powerIntervalFromScaled (149822380887882353/125000000000000000:ℚ) (13014403387113,13019297180471), powerIntervalFromScaled (616698829637811743/500000000000000000:ℚ) (13567931082198,13573839760156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1321252066751/822319104000:ℚ) (28250114122575,28384396157332), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897)⟩,⟨powerIntervalFromScaled (142134621873694853/125000000000000000:ℚ) (12054491504368,12057705986392), powerIntervalFromScaled (586021761069711743/500000000000000000:ℚ) (12597425597071,12601577020933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (456110992789/274106368000:ℚ) (30501528064555,30657244062407), powerIntervalFromScaled (228519249321/137053184000:ℚ) (30637527482867,30794563351203)⟩,⟨powerIntervalFromScaled (170277296148444853/125000000000000000:ℚ) (15677181065830,15687242500609), powerIntervalFromScaled (699946374635011743/500000000000000000:ℚ) (16311784495137,16323177456960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259), powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691)⟩,⟨powerIntervalFromScaled (1204287019951894303/1000000000000000000:ℚ) (13104651093144,13109708095081), powerIntervalFromScaled (1239284588610990953/1000000000000000000:ℚ) (13662227907355,13668312732437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897), powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28511350628446,28648078486468)⟩,⟨powerIntervalFromScaled (1143504932444994303/1000000000000000000:ℚ) (12153738270891,12157121457706), powerIntervalFromScaled (1178660149288690953/1000000000000000000:ℚ) (12701001401113,12705335410135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (228519249321/137053184000:ℚ) (30637527482867,30794563351203), powerIntervalFromScaled (5387835347/3224780800:ℚ) (30773855731999,30932217455613)⟩,⟨powerIntervalFromScaled (1369200775930994303/1000000000000000000:ℚ) (15794200730303,15804504977181), powerIntervalFromScaled (1407074046203190953/1000000000000000000:ℚ) (16433639245473,16445291966897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288)⟩,⟨powerIntervalFromScaled (151247661180821023/125000000000000000:ℚ) (13194876079108,13200097136671), powerIntervalFromScaled (1245157968407437343/1000000000000000000:ℚ) (13756510820571,13762772697037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28511350628446,28648078486468), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674)⟩,⟨powerIntervalFromScaled (143740413682046023/125000000000000000:ℚ) (12253090462950,12256643694048), powerIntervalFromScaled (1185267423246037343/1000000000000000000:ℚ) (12804694861415,12809212872474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5387835347/3224780800:ℚ) (30773855731999,30932217455613), powerIntervalFromScaled (114723377587/68526592000:ℚ) (30910512938638,31070206511421)⟩,⟨powerIntervalFromScaled (172021727476458523/125000000000000000:ℚ) (15911334503191,15921883040495), powerIntervalFromScaled (1414246222720737343/1000000000000000000:ℚ) (16555621714844,16567535762235)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739)⟩,⟨powerIntervalFromScaled (303915455822105683/250000000000000000:ℚ) (13285075937128,13290461886219), powerIntervalFromScaled (1251017764208626843/1000000000000000000:ℚ) (13850777342009,13857217162650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674), powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28773894275405,28913091309910)⟩,⟨powerIntervalFromScaled (289083019056080683/250000000000000000:ℚ) (12352545713883,12356270318945), powerIntervalFromScaled (1191865312225726843/1000000000000000000:ℚ) (12908503554894,12913206974840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114723377587/68526592000:ℚ) (30910512938638,31070206511421), powerIntervalFromScaled (459821016201/274106368000:ℚ) (31047499229266,31208530654189)⟩,⟨powerIntervalFromScaled (345784367666730683/250000000000000000:ℚ) (16028580037160,16039374332771), powerIntervalFromScaled (1421409246653626843/1000000000000000000:ℚ) (16677729496982,16689906426036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556)⟩,⟨powerIntervalFromScaled (152666073668373787/125000000000000000:ℚ) (13375248271750,13380799937148), powerIntervalFromScaled (314215985433959887/250000000000000000:ℚ) (13945025004192,13951643650348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28773894275405,28913091309910), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336)⟩,⟨powerIntervalFromScaled (145341400388998787/125000000000000000:ℚ) (12452101670079,12455998968984), powerIntervalFromScaled (299613446153459887/250000000000000000:ℚ) (13012425071393,13017315297061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (459821016201/274106368000:ℚ) (31047499229266,31208530654189), powerIntervalFromScaled (230374261027/137053184000:ℚ) (31184814730154,31347190019264)⟩,⟨powerIntervalFromScaled (173761462312261287/125000000000000000:ℚ) (16145934996304,16156976507666), powerIntervalFromScaled (357140771501659887/250000000000000000:ℚ) (16799960196958,16812401552716)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078)⟩,⟨powerIntervalFromScaled (1226981555657337929/1000000000000000000:ℚ) (13465390699818,13471108895194), powerIntervalFromScaled (315674116721613597/250000000000000000:ℚ) (14039251351889,14046049693470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336), powerIntervalFromScaled (267589434421/164463820800:ℚ) (29037746103367,29179435741883)⟩,⟨powerIntervalFromScaled (1169120660642637929/1000000000000000000:ℚ) (12551755990801,12555827293638), powerIntervalFromScaled (301258202241738597/250000000000000000:ℚ) (13116457013536,13121535431751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230374261027/137053184000:ℚ) (31184814730154,31347190019264), powerIntervalFromScaled (461676027907/274106368000:ℚ) (31322459567369,31486184741771)⟩,⟨powerIntervalFromScaled (1397036473467637929/1000000000000000000:ℚ) (16263397056004,16274687230133), powerIntervalFromScaled (358926927238938597/250000000000000000:ℚ) (16922311431057,16935018747907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471)⟩,⟨powerIntervalFromScaled (308155172604690771/250000000000000000:ℚ) (13555500850355,13561386378304), powerIntervalFromScaled (634257652865959643/500000000000000000:ℚ) (14133453942002,14140432837507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (29037746103367,29179435741883), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247)⟩,⟨powerIntervalFromScaled (293875104874465771/250000000000000000:ℚ) (12651506348034,12655752955112), powerIntervalFromScaled (605801177004759643/500000000000000000:ℚ) (13220596996557,13225864984144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461676027907/274106368000:ℚ) (31322459567369,31486184741771), powerIntervalFromScaled (1445636043/856582400:ℚ) (31460433866774,31625514956620)⟩,⟨powerIntervalFromScaled (350992941474515771/250000000000000000:ℚ) (16380963902811,16392504176308), powerIntervalFromScaled (721421541923409643/500000000000000000:ℚ) (17044780826664,17057755628352)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727)⟩,⟨powerIntervalFromScaled (309561490498291481/250000000000000000:ℚ) (13645576364461,13651630016516), powerIntervalFromScaled (159290053064509049/125000000000000000:ℚ) (14227630343455,14234790639992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29302907148734,29447112892897)⟩,⟨powerIntervalFromScaled (295467612629241481/250000000000000000:ℚ) (12751350426347,12755773628203), powerIntervalFromScaled (152270298579134049/125000000000000000:ℚ) (13324842648172,13330301571965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1445636043/856582400:ℚ) (31460433866774,31625514956620), powerIntervalFromScaled (463531039613/274106368000:ℚ) (31598737754023,31765180798503)⟩,⟨powerIntervalFromScaled (352724386567691481/250000000000000000:ℚ) (16498633234342,16510425033403), powerIntervalFromScaled (181246147399209049/125000000000000000:ℚ) (17167366022143,17180609821782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669)⟩,⟨powerIntervalFromScaled (1243857338903581173/1000000000000000000:ℚ) (13735614895200,13741837451856), powerIntervalFromScaled (1280111789653612241/1000000000000000000:ℚ) (14321778137089,14329120670398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29302907148734,29447112892897), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070)⟩,⟨powerIntervalFromScaled (1188230724694281173/1000000000000000000:ℚ) (12851285922727,12855887000141), powerIntervalFromScaled (1224712881893712241/1000000000000000000:ℚ) (13429191608416,13434842825265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (463531039613/274106368000:ℚ) (31598737754023,31765180798503), powerIntervalFromScaled (232229272733/137053184000:ℚ) (31737371354571,31905182401897)⟩,⟨powerIntervalFromScaled (1417813785223181173/1000000000000000000:ℚ) (16616402759145,16628447499571), powerIntervalFromScaled (1457085963676412241/1000000000000000000:ℚ) (17290064666727,17303578966806)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669), powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946)⟩,⟨powerIntervalFromScaled (249890957966432639/200000000000000000:ℚ) (13825614107491,13832006338225), powerIntervalFromScaled (51435574709129781/40000000000000000:ℚ) (14415894915557,14423420510026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29569378444421,29716123869774)⟩,⟨powerIntervalFromScaled (238916242635632639/200000000000000000:ℚ) (12951310546443,12956090770445), powerIntervalFromScaled (49250152120441781/40000000000000000:ℚ) (13533641529507,13539486386290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232229272733/137053184000:ℚ) (31737371354571,31905182401897), powerIntervalFromScaled (465386051319/274106368000:ℚ) (31876334793667,32045519901063)⟩,⟨powerIntervalFromScaled (284944090709752639/200000000000000000:ℚ) (16734270196607,16746569283815), powerIntervalFromScaled (58567736245597781/40000000000000000:ℚ) (17412874420409,17426660712803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037)⟩,⟨powerIntervalFromScaled (1255038283619043383/1000000000000000000:ℚ) (13915571678000,13922134341298), powerIntervalFromScaled (1291653125490826713/1000000000000000000:ℚ) (14509978283211,14517687751899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29569378444421,29716123869774), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789)⟩,⟨powerIntervalFromScaled (1200921887269543383/1000000000000000000:ℚ) (13051422018905,13056382650787), powerIntervalFromScaled (1237785121366026713/1000000000000000000:ℚ) (13638190075707,13644229909334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (465386051319/274106368000:ℚ) (31876334793667,32045519901063), powerIntervalFromScaled (116578389293/68526592000:ℚ) (32015628196357,32186193430049)⟩,⟨powerIntervalFromScaled (1431617522194143383/1000000000000000000:ℚ) (16852233276825,16864788105860), powerIntervalFromScaled (1471291475592026713/1000000000000000000:ℚ) (17535792953830,17549852719805)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250)⟩,⟨powerIntervalFromScaled (630303894630132081/500000000000000000:ℚ) (14005485295037,14012219138412), powerIntervalFromScaled (1297403029857914823/1000000000000000000:ℚ) (14604025856008,14611920000664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29837161019884,29986469775671)⟩,⟨powerIntervalFromScaled (603626359209832081/500000000000000000:ℚ) (13151618073512,13156760364837), powerIntervalFromScaled (1244306806500014823/1000000000000000000:ℚ) (13742834923183,13749071060612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116578389293/68526592000:ℚ) (32015628196357,32186193430049), powerIntervalFromScaled (18689642521/10964254720:ℚ) (32155251687489,32327203122688)⟩,⟨powerIntervalFromScaled (719252481128982081/500000000000000000:ℚ) (16970289740502,16983101696047), powerIntervalFromScaled (1478380141201714823/1000000000000000000:ℚ) (17658817948166,17673152658394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726)⟩,⟨powerIntervalFromScaled (1266163275907025761/1000000000000000000:ℚ) (14095352658462,14102258418477), powerIntervalFromScaled (1303139047910471887/1000000000000000000:ℚ) (14698035261411,14706114872497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29837161019884,29986469775671), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744)⟩,⟨powerIntervalFromScaled (1213573678229525761/1000000000000000000:ℚ) (13251896455529,13257221648145), powerIntervalFromScaled (1250818828112271887/1000000000000000000:ℚ) (13847573759868,13854007518109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18689642521/10964254720:ℚ) (32155251687489,32327203122688), powerIntervalFromScaled (234084284439/137053184000:ℚ) (32295205391705,32468549112602)⟩,⟨powerIntervalFromScaled (1445382744990025761/1000000000000000000:ℚ) (17088437338851,17101507795237), powerIntervalFromScaled (1485459372298071887/1000000000000000000:ℚ) (17781947095036,17796558209600)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30616717887300,30773551618433)⟩,⟨powerIntervalFromScaled (1271704712863156371/1000000000000000000:ℚ) (14185171479568,14192249881859), powerIntervalFromScaled (654430573445675439/500000000000000000:ℚ) (14792004138277,14800269994988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (30106255901146,30258151710112)⟩,⟨powerIntervalFromScaled (1219884738447656371/1000000000000000000:ℚ) (13352254921942,13357764247993), powerIntervalFromScaled (628660578029625439/500000000000000000:ℚ) (13952404285339,13959036971464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234084284439/137053184000:ℚ) (32295205391705,32468549112602), powerIntervalFromScaled (469096074731/274106368000:ℚ) (32435489433451,32610231533198)⟩,⟨powerIntervalFromScaled (1452250841788456371/1000000000000000000:ℚ) (17206673833467,17220004154688), powerIntervalFromScaled (746264569183925439/500000000000000000:ℚ) (17905178096381,17920067064787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30616717887300,30773551618433), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173)⟩,⟨powerIntervalFromScaled (159654008698074653/125000000000000000:ℚ) (14274939481000,14282191240298), powerIntervalFromScaled (1314569294204754251/1000000000000000000:ℚ) (14885930136780,14894383007064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (30106255901146,30258151710112), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652)⟩,⟨powerIntervalFromScaled (153273233871149653/125000000000000000:ℚ) (13452691241335,13458385923271), powerIntervalFromScaled (1263813760352654251/1000000000000000000:ℚ) (14057324210679,14064157121836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (469096074731/274106368000:ℚ) (32435489433451,32610231533198), powerIntervalFromScaled (58752947573/34263296000:ℚ) (32576103936970,32752250517676)⟩,⟨powerIntervalFromScaled (182388653024962153/125000000000000000:ℚ) (17324996996248,17338588535969), powerIntervalFromScaled (1499589409055054251/1000000000000000000:ℚ) (18028508664382,18043676925567)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30871525907525,31030839231580)⟩,⟨powerIntervalFromScaled (16034316445964819/12500000000000000:ℚ) (14364654396644,14372080216799), powerIntervalFromScaled (1320263457414004101/1000000000000000000:ℚ) (14979810918298,14988451558879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016)⟩,⟨powerIntervalFromScaled (15405963097924819/12500000000000000:ℚ) (13553203193753,13559084444341), powerIntervalFromScaled (1270296611157604101/1000000000000000000:ℚ) (14162331258349,14169365681767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/34263296000:ℚ) (32576103936970,32752250517676), powerIntervalFromScaled (470951086437/274106368000:ℚ) (32717049026310,32894606199021)⟩,⟨powerIntervalFromScaled (18324473298948569/12500000000000000:ℚ) (17443404609275,17457258710843), powerIntervalFromScaled (1506640154158104101/1000000000000000000:ℚ) (18151936521340,18167385503683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30871525907525,31030839231580), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120)⟩,⟨powerIntervalFromScaled (128824442089568843/100000000000000000:ℚ) (14454313971542,14461914545543), powerIntervalFromScaled (265188720848037787/200000000000000000:ℚ) (15073644155330,15082473311727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635)⟩,⟨powerIntervalFromScaled (123875824122518843/100000000000000000:ℚ) (13653788570575,13659857592912), powerIntervalFromScaled (255353935758337787/200000000000000000:ℚ) (14267423162072,14274660375073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470951086437/274106368000:ℚ) (32717049026310,32894606199021), powerIntervalFromScaled (47187859229/27410636800:ℚ) (32858324825318,33037298710010)⟩,⟨powerIntervalFromScaled (147279673277418843/100000000000000000:ℚ) (17561894464723,17576012461182), powerIntervalFromScaled (302736268725837787/200000000000000000:ℚ) (18275459399589,18291190520920)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120), powerIntervalFromScaled (345271150699/205579776000:ℚ) (31127481882484,31289295733092)⟩,⟨powerIntervalFromScaled (80858084696400059/62500000000000000:ℚ) (14543915961796,14551691971798), powerIntervalFromScaled (53264388102431907/40000000000000000:ℚ) (15167427531399,15176445937949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716)⟩,⟨powerIntervalFromScaled (77814338966800059/62500000000000000:ℚ) (13754445174407,13760703161930), powerIntervalFromScaled (51329317348927907/40000000000000000:ℚ) (14372597666702,14380038936711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47187859229/27410636800:ℚ) (32858324825318,33037298710010), powerIntervalFromScaled (472806098143/274106368000:ℚ) (32999931457643,33180328183214)⟩,⟨powerIntervalFromScaled (92476612672206309/62500000000000000:ℚ) (17680464364761,17694847578861), powerIntervalFromScaled (60828517902919907/40000000000000000:ℚ) (18399075041405,18415089709017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (31127481882484,31289295733092), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630)⟩,⟨powerIntervalFromScaled (162400011058156523/125000000000000000:ℚ) (14633458134473,14641410251814), powerIntervalFromScaled (267452344081600517/200000000000000000:ℚ) (15261158740964,15270367120842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247)⟩,⟨powerIntervalFromScaled (156411320878806523/125000000000000000:ℚ) (13855170818929,13861618955427), powerIntervalFromScaled (257937269313940517/200000000000000000:ℚ) (14477852528112,14485499112665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472806098143/274106368000:ℚ) (32999931457643,33180328183214), powerIntervalFromScaled (6966670647/4030976000:ℚ) (33141869046741,33323694750990)⟩,⟨powerIntervalFromScaled (185805630747644023/125000000000000000:ℚ) (17799112121443,17813761865653), powerIntervalFromScaled (305546987248800517/200000000000000000:ℚ) (18522781198892,18539080809548)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31384586634805,31548922004702)⟩,⟨powerIntervalFromScaled (1304656591056767097/1000000000000000000:ℚ) (14722938267513,14731067152744), powerIntervalFromScaled (1342899625967431581/1000000000000000000:ℚ) (15354835489332,15364234554576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994)⟩,⟨powerIntervalFromScaled (1257541644516067097/1000000000000000000:ℚ) (13955963328806,13962602788435), powerIntervalFromScaled (1296129888096631581/1000000000000000000:ℚ) (14583185513070,14591038659829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6966670647/4030976000:ℚ) (33141869046741,33323694750990), powerIntervalFromScaled (474661109849/274106368000:ℚ) (33284137715868,33467398545492)⟩,⟨powerIntervalFromScaled (1493254434715067097/1000000000000000000:ℚ) (17917835556639,17932753133157), powerIntervalFromScaled (1534747280046431581/1000000000000000000:ℚ) (18646575633909,18663161573854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31384586634805,31548922004702), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109)⟩,⟨powerIntervalFromScaled (1310098833252736613/1000000000000000000:ℚ) (14812354149649,14820660452553), powerIntervalFromScaled (1348523387576263927/1000000000000000000:ℚ) (15448455492564,15458045944094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994), powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503)⟩,⟨powerIntervalFromScaled (1263782628668936613/1000000000000000000:ℚ) (14056820539550,14063652486840), powerIntervalFromScaled (1302563529215663927/1000000000000000000:ℚ) (14688594399126,14696655345886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (474661109849/274106368000:ℚ) (33284137715868,33467398545492), powerIntervalFromScaled (237794307851/137053184000:ℚ) (33426737588087,33611439698665)⟩,⟨powerIntervalFromScaled (1500053941359036613/1000000000000000000:ℚ) (18036632501913,18051819202682), powerIntervalFromScaled (1541749949531863927/1000000000000000000:ℚ) (18770456117964,18787329762934)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31642840984612,31809718925490)⟩,⟨powerIntervalFromScaled (328881696382725681/250000000000000000:ℚ) (14901703580316,14910187939931), powerIntervalFromScaled (270826594744520509/200000000000000000:ℚ) (15542016477403,15551799005042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101)⟩,⟨powerIntervalFromScaled (317503373092350681/250000000000000000:ℚ) (14157740297417,14164765887288), powerIntervalFromScaled (261797448196740509/200000000000000000:ℚ) (14794076974502,14802346949200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (237794307851/137053184000:ℚ) (33426737588087,33611439698665), powerIntervalFromScaled (95303224311/54821273600:ℚ) (33569668786265,33755818342249)⟩,⟨powerIntervalFromScaled (376710884613350681/250000000000000000:ℚ) (18155500798457,18170957905172), powerIntervalFromScaled (309748583079700509/200000000000000000:ℚ) (18894420432136,18911583147371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31642840984612,31809718925490), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318)⟩,⟨powerIntervalFromScaled (1320940418509341411/1000000000000000000:ℚ) (14990984369560,14999647414206), powerIntervalFromScaled (1359728353043269711/1000000000000000000:ℚ) (15635516181175,15645491463673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898)⟩,⟨powerIntervalFromScaled (1276234208633041411/1000000000000000000:ℚ) (14258720459288,14265940837061), powerIntervalFromScaled (1315400994601269711/1000000000000000000:ℚ) (14899631037978,14908111258709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95303224311/54821273600:ℚ) (33569668786265,33755818342249), powerIntervalFromScaled (29840226713/17131648000:ℚ) (33712931433076,33900534607777)⟩,⟨powerIntervalFromScaled (1513623198674641411/1000000000000000000:ℚ) (18274438296979,18290167081102), powerIntervalFromScaled (1555726148489169711/1000000000000000000:ℚ) (19018466366973,19035919507226)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31902245749544,32071687371904)⟩,⟨powerIntervalFromScaled (1326339702945473261/1000000000000000000:ℚ) (15080194337962,15089036685259), powerIntervalFromScaled (682654747161370529/500000000000000000:ℚ) (15728952351714,15739121056770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785)⟩,⟨powerIntervalFromScaled (1282444750609473261/1000000000000000000:ℚ) (14359758892560,14367175193968), powerIntervalFromScaled (660902380705420529/500000000000000000:ℚ) (15005254398779,15013946073801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29840226713/17131648000:ℚ) (33712931433076,33900534607777), powerIntervalFromScaled (478371133261/274106368000:ℚ) (33856525651002,34045588626580)⟩,⟨powerIntervalFromScaled (1520392894834873261/1000000000000000000:ℚ) (18393442857632,18409444580403), powerIntervalFromScaled (781349809895170529/500000000000000000:ℚ) (19142591722417,19160336631963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31902245749544,32071687371904), powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396)⟩,⟨powerIntervalFromScaled (332931152433617983/250000000000000000:ℚ) (15169331316549,15178353573445), powerIntervalFromScaled (685438183245958943/500000000000000000:ℚ) (15822322747279,15832685531564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438)⟩,⟨powerIntervalFromScaled (322161272895317983/250000000000000000:ℚ) (14460853475039,14468466826241), powerIntervalFromScaled (664099256448058943/500000000000000000:ℚ) (15110944876479,15119849204227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (478371133261/274106368000:ℚ) (33856525651002,34045588626580), powerIntervalFromScaled (239649319557/137053184000:ℚ) (34000451562329,34190980529782)⟩,⟨powerIntervalFromScaled (381788149970067983/250000000000000000:ℚ) (18512512349918,18528788262369), powerIntervalFromScaled (784831650215258943/500000000000000000:ℚ) (19266794307707,19284832320356)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396), powerIntervalFromScaled (70093673239/41115955200:ℚ) (32162801744769,32334828217780)⟩,⟨powerIntervalFromScaled (53483804396328437/40000000000000000:ℚ) (15258393146715,15267595909509), powerIntervalFromScaled (275285787725352233/200000000000000000:ℚ) (15915625136479,15926182645656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316)⟩,⟨powerIntervalFromScaled (51793408198488437/40000000000000000:ℚ) (14562002094825,14569813612416), powerIntervalFromScaled (266916444136072233/200000000000000000:ℚ) (15216700300885,15225818469983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239649319557/137053184000:ℚ) (34000451562329,34190980529782), powerIntervalFromScaled (480226144967/274106368000:ℚ) (34144709289154,34336710448307)⟩,⟨powerIntervalFromScaled (61356091475572437/40000000000000000:ℚ) (18631644652599,18648195995565), powerIntervalFromScaled (315323432335892233/200000000000000000:ℚ) (19391071941310,19409404380418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (32162801744769,32334828217780), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877)⟩,⟨powerIntervalFromScaled (1342451174634174201/1000000000000000000:ℚ) (15347377680145,15356761534509), powerIntervalFromScaled (1381967179946187231/1000000000000000000:ℚ) (16008857298177,16019610166924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663)⟩,⟨powerIntervalFromScaled (1301015064297074201/1000000000000000000:ℚ) (14663202650225,14671213441254), powerIntervalFromScaled (1340955856524787231/1000000000000000000:ℚ) (15322518511939,15331851701206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (480226144967/274106368000:ℚ) (34144709289154,34336710448307), powerIntervalFromScaled (24057682541/13705318400:ℚ) (34289298953382,34482778512873)⟩,⟨powerIntervalFromScaled (1540641929072674201/1000000000000000000:ℚ) (18750837653629,18767665657759), powerIntervalFromScaled (1583561174945787231/1000000000000000000:ℚ) (19515422450817,19534050629294)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877), powerIntervalFromScaled (117255890023/68526592000:ℚ) (32424509783000,32599142334352)⟩,⟨powerIntervalFromScaled (134779277521351357/100000000000000000:ℚ) (15436282778725,15445848299730), powerIntervalFromScaled (346872764953072793/250000000000000000:ℚ) (16102017021440,16112965873474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511)⟩,⟨powerIntervalFromScaled (130718464325911357/100000000000000000:ℚ) (14764453049628,14772664211604), powerIntervalFromScaled (336829848082047793/250000000000000000:ℚ) (15428397359620,15437946738089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/13705318400:ℚ) (34289298953382,34482778512873), powerIntervalFromScaled (482081156673/274106368000:ℚ) (34434220676726,34629184853998)⟩,⟨powerIntervalFromScaled (154737149977081357/100000000000000000:ℚ) (18870089250050,18887195135824), powerIntervalFromScaled (397623827944222793/250000000000000000:ℚ) (19639843672883,19658768893207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (32424509783000,32599142334352), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705)⟩,⟨powerIntervalFromScaled (270623976616179523/200000000000000000:ℚ) (15525106314483,15534854066621), powerIntervalFromScaled (278600109545505951/200000000000000000:ℚ) (16195102105436,16206247553535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511), powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675)⟩,⟨powerIntervalFromScaled (262668783129979523/200000000000000000:ℚ) (14865751211424,14874163832333), powerIntervalFromScaled (270734560024905951/200000000000000000:ℚ) (15534334703838,15544101430760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (482081156673/274106368000:ℚ) (34434220676726,34629184853998), powerIntervalFromScaled (241504331263/137053184000:ℚ) (34579474580712,34775929602000)⟩,⟨powerIntervalFromScaled (310818194490699523/200000000000000000:ℚ) (18989397347925,19006782325662), powerIntervalFromScaled (319483908771405951/200000000000000000:ℚ) (19764333453135,19783557007361)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705), powerIntervalFromScaled (353066973943/205579776000:ℚ) (32687370674517,32864630590277)⟩,⟨powerIntervalFromScaled (1358432469802194619/1000000000000000000:ℚ) (15613846169492,15623776706702), powerIntervalFromScaled (174811951666774217/125000000000000000:ℚ) (16288110359375,16299453005401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760)⟩,⟨powerIntervalFromScaled (1319492855397394619/1000000000000000000:ℚ) (14967095063885,14975710222202), powerIntervalFromScaled (170002006510311717/125000000000000000:ℚ) (15640328414339,15650313639198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241504331263/137053184000:ℚ) (34579474580712,34775929602000), powerIntervalFromScaled (483936168379/274106368000:ℚ) (34725060786674,34923012886994)⟩,⟨powerIntervalFromScaled (1560800320718394619/1000000000000000000:ℚ) (19108759862256,19126425132129), powerIntervalFromScaled (200541730375736717/125000000000000000:ℚ) (19888889646092,19908412815865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (32687370674517,32864630590277), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251)⟩,⟨powerIntervalFromScaled (1363730507074195951/1000000000000000000:ℚ) (15702500235813,15712614101503), powerIntervalFromScaled (140397622641338017/100000000000000000:ℚ) (16381039602435,16392580037357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156)⟩,⟨powerIntervalFromScaled (1325631436555595951/1000000000000000000:ℚ) (15068482545092,15077301309793), powerIntervalFromScaled (136634912050388017/100000000000000000:ℚ) (15746376370611,15756581233136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (483936168379/274106368000:ℚ) (34725060786674,34923012886994), powerIntervalFromScaled (60607959279/34263296000:ℚ) (34870979415759,35070434838898)⟩,⟨powerIntervalFromScaled (1567499518289895951/1000000000000000000:ℚ) (19228174716900,19246121468949), powerIntervalFromScaled (161123818117808017/100000000000000000:ℚ) (20013510115097,20033334171664)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32951385227175,33131293851648)⟩,⟨powerIntervalFromScaled (684506983361255881/500000000000000000:ℚ) (15791066415404,15801364142478), powerIntervalFromScaled (352360589220725219/250000000000000000:ℚ) (16473887663680,16485626467596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046)⟩,⟨powerIntervalFromScaled (665879816651155881/500000000000000000:ℚ) (15169911602813,15178935033388), powerIntervalFromScaled (343167994455675219/250000000000000000:ℚ) (15852476461792,15862902091966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60607959279/34263296000:ℚ) (34870979415759,35070434838898), powerIntervalFromScaled (97158236017/54821273600:ℚ) (35017230588925,35218195587429)⟩,⟨powerIntervalFromScaled (787094269508905881/500000000000000000:ℚ) (19347639844495,19365869258638), powerIntervalFromScaled (404533132615250219/250000000000000000:ℚ) (20138192732231,20158318936447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32951385227175,33131293851648), powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333)⟩,⟨powerIntervalFromScaled (1374282820701719909/1000000000000000000:ℚ) (15879542620072,15890024730952), powerIntervalFromScaled (282978794959396057/200000000000000000:ℚ) (16566652381999,16578590124159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400)⟩,⟨powerIntervalFromScaled (1337877419939219909/1000000000000000000:ℚ) (15271380194430,15280609340899), powerIntervalFromScaled (275796919320736057/200000000000000000:ℚ) (15958626586571,15969274104645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97158236017/54821273600:ℚ) (35017230588925,35218195587429), powerIntervalFromScaled (243359342969/137053184000:ℚ) (35163814426944,35366295262106)⟩,⟨powerIntervalFromScaled (1580867356876719909/1000000000000000000:ℚ) (19467153186388,19485666432435), powerIntervalFromScaled (325003372614856057/200000000000000000:ℚ) (20262935378242,20283364980588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333), powerIntervalFromScaled (118555193897/68526592000:ℚ) (33216554246427,33399132982012)⟩,⟨powerIntervalFromScaled (86221065068288959/62500000000000000:ℚ) (15967926771371,15978593778023), powerIntervalFromScaled (284066210068852781/200000000000000000:ℚ) (16659331606027,16671468844860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978)⟩,⟨powerIntervalFromScaled (83999048180601459/62500000000000000:ℚ) (15372886286834,15382322189755), powerIntervalFromScaled (277057389908172781/200000000000000000:ℚ) (16064824653099,16075695169602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243359342969/137053184000:ℚ) (35163814426944,35366295262106), powerIntervalFromScaled (487646191791/274106368000:ℚ) (35310731050401,35514733992251)⟩,⟨powerIntervalFromScaled (99220996622757709/62500000000000000:ℚ) (19586712692550,19605510930215), powerIntervalFromScaled (326378230273632781/200000000000000000:ℚ) (20387735942469,20408470183060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (118555193897/68526592000:ℚ) (33216554246427,33399132982012), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232)⟩,⟨powerIntervalFromScaled (43274268753210143/31250000000000000:ℚ) (16056216800564,16067069204520), powerIntervalFromScaled (1425753553847141707/1000000000000000000:ℚ) (16751923194085,16764260477215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978), powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331)⟩,⟨powerIntervalFromScaled (42190051896822643/31250000000000000:ℚ) (15474427856342,15484071546829), powerIntervalFromScaled (1391579009457041707/1000000000000000000:ℚ) (16171068578902,16182163194656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (487646191791/274106368000:ℚ) (35310731050401,35514733992251), powerIntervalFromScaled (122143424411/68526592000:ℚ) (35457980579694,35663511906988)⟩,⟨powerIntervalFromScaled (49818571265628893/31250000000000000:ℚ) (19706316321512,19725400700430), powerIntervalFromScaled (1638755367822741707/1000000000000000000:ℚ) (20512592322775,20533632431370)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232), powerIntervalFromScaled (4199586889/2418585600:ℚ) (33482878535338,33668148842386)⟩,⟨powerIntervalFromScaled (1390001470063821367/1000000000000000000:ℚ) (16144410648527,16155448940914), powerIntervalFromScaled (1431161455760443821/1000000000000000000:ℚ) (16844425014104,16856962878383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331), powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803)⟩,⟨powerIntervalFromScaled (1356168064030021367/1000000000000000000:ℚ) (15576002888607,15585855388341), powerIntervalFromScaled (1397860749302143821/1000000000000000000:ℚ) (16277356290795,16288676096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122143424411/68526592000:ℚ) (35457980579694,35663511906988), powerIntervalFromScaled (28794188441/16123904000:ℚ) (35605563135036,35812629135245)⟩,⟨powerIntervalFromScaled (1600842334825621367/1000000000000000000:ℚ) (19825962040288,19845333700022), powerIntervalFromScaled (1645609485046343821/1000000000000000000:ℚ) (20637502425465,20658849621485)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (4199586889/2418585600:ℚ) (33482878535338,33668148842386), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33616474156223,33803098314707)⟩,⟨powerIntervalFromScaled (1395211623431691811/1000000000000000000:ℚ) (16232506265700,16243730927260), powerIntervalFromScaled (1436554726670276691/1000000000000000000:ℚ) (16936834943568,16949573915089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531)⟩,⟨powerIntervalFromScaled (1362243955667891811/1000000000000000000:ℚ) (15677609378520,15687671699763), powerIntervalFromScaled (1404132142152676691/1000000000000000000:ℚ) (16383685724798,16395231802737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28794188441/16123904000:ℚ) (35605563135036,35812629135245), powerIntervalFromScaled (9808574187/5482127360:ℚ) (35753478836457,35962085805756)⟩,⟨powerIntervalFromScaled (1607480083401491811/1000000000000000000:ℚ) (19945647824299,19965307894358), powerIntervalFromScaled (1652453475775176691/1000000000000000000:ℚ) (20762464165234,20784119657768)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33616474156223,33803098314707), powerIntervalFromScaled (358264189439/205579776000:ℚ) (33750358894598,33938342291276)⟩,⟨powerIntervalFromScaled (700203516392246091/500000000000000000:ℚ) (16320501612007,16331913113125), powerIntervalFromScaled (90120833580792529/62500000000000000:ℚ) (17029150869437,17042091463565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442)⟩,⟨powerIntervalFromScaled (684154655256696091/500000000000000000:ℚ) (15779245330142,15789518475749), powerIntervalFromScaled (88149572575580029/62500000000000000:ℚ) (16490054826033,16501828247550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9808574187/5482127360:ℚ) (35753478836457,35962085805756), powerIntervalFromScaled (491356215203/274106368000:ℚ) (35901727803800,36111882047057)⟩,⟨powerIntervalFromScaled (807053750403946091/500000000000000000:ℚ) (20065371657316,20085321257166), powerIntervalFromScaled (103705457054423779/62500000000000000:ℚ) (20887475465071,20909440452888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (358264189439/205579776000:ℚ) (33750358894598,33938342291276), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013)⟩,⟨powerIntervalFromScaled (1405587670822190937/1000000000000000000:ℚ) (16408394656800,16419993457527), powerIntervalFromScaled (144729725847272899/100000000000000000:ℚ) (17121370688087,17134513409483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260)⟩,⟨powerIntervalFromScaled (1374364103584590937/1000000000000000000:ℚ) (15880908756605,15891393720041), powerIntervalFromScaled (141664377979742899/100000000000000000:ℚ) (16596461548671,16608463375870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (491356215203/274106368000:ℚ) (35901727803800,36111882047057), powerIntervalFromScaled (15383866283/8565824000:ℚ) (36050310156728,36262017987492)⟩,⟨powerIntervalFromScaled (1620724561742390937/1000000000000000000:ℚ) (20185131531371,20205371770449), powerIntervalFromScaled (166611096932062899/100000000000000000:ℚ) (21012534256220,21034809927784)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013), powerIntervalFromScaled (1440852581/822319104:ℚ) (34153748811108,34345842314917)⟩,⟨powerIntervalFromScaled (175307274639616371/125000000000000000:ℚ) (16355283366110,16366768906233), powerIntervalFromScaled (1466259274206161673/1000000000000000000:ℚ) (17448621544358,17462487240665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485)⟩,⟨powerIntervalFromScaled (171514124595866371/125000000000000000:ℚ) (15843087565601,15853493618788), powerIntervalFromScaled (1437392067162961673/1000000000000000000:ℚ) (16951196350668,16963966641057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/8565824000:ℚ) (36050310156728,36262017987492), powerIntervalFromScaled (247069366381/137053184000:ℚ) (36348475497065,36563309478169)⟩,⟨powerIntervalFromScaled (202379490971466371/125000000000000000:ℚ) (20154548374065,20174714295539), powerIntervalFromScaled (1688005990531361673/1000000000000000000:ℚ) (21415380454794,21438664125169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (34153748811108,34345842314917), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712)⟩,⟨powerIntervalFromScaled (1412657747609602219/1000000000000000000:ℚ) (16528581055367,16540437061695), powerIntervalFromScaled (738486202788016451/500000000000000000:ℚ) (17634365075017,17648645038498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485), powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896)⟩,⟨powerIntervalFromScaled (1384081925827202219/1000000000000000000:ℚ) (16044502334468,16055330099578), powerIntervalFromScaled (724954327847216451/500000000000000000:ℚ) (17166323723667,17179565230823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247069366381/137053184000:ℚ) (36348475497065,36563309478169), powerIntervalFromScaled (123998436117/68526592000:ℚ) (36647975811114,36865961300671)⟩,⟨powerIntervalFromScaled (1632130416205302219/1000000000000000000:ℚ) (20392084031816,20412828905833), powerIntervalFromScaled (850835094085966451/500000000000000000:ℚ) (21667996149874,21691917456862)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34695655710868,34893305208239)⟩,⟨powerIntervalFromScaled (1422797634448281761/1000000000000000000:ℚ) (16701429710373,16713657811250), powerIntervalFromScaled (1487626360352349447/1000000000000000000:ℚ) (17819690951905,17834387039681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932)⟩,⟨powerIntervalFromScaled (1396008066292381761/1000000000000000000:ℚ) (16245986075021,16257239313962), powerIntervalFromScaled (1462383272821649447/1000000000000000000:ℚ) (17381571286946,17395288132900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123998436117/68526592000:ℚ) (36647975811114,36865961300671), powerIntervalFromScaled (248924378087/137053184000:ℚ) (36948812049621,37169974474815)⟩,⟨powerIntervalFromScaled (1645182932176181761/1000000000000000000:ℚ) (20629721971544,20651050007920), powerIntervalFromScaled (1715293287009949447/1000000000000000000:ℚ) (21920771600263,21945335164335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34695655710868,34893305208239), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895)⟩,⟨powerIntervalFromScaled (143287764546421549/100000000000000000:ℚ) (16873813585034,16886415327801), powerIntervalFromScaled (749110455343744107/500000000000000000:ℚ) (18004582729277,18019696713511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807)⟩,⟨powerIntervalFromScaled (140789122433141549/100000000000000000:ℚ) (16447523358541,16459205759113), powerIntervalFromScaled (737407855139344107/500000000000000000:ℚ) (17596923048645,17611119278379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248924378087/137053184000:ℚ) (36948812049621,37169974474815), powerIntervalFromScaled (12492594197/6852659200:ℚ) (37250985160460,37475350017371)⟩,⟨powerIntervalFromScaled (165819327933951549/100000000000000000:ℚ) (20867446560420,20889361889739), powerIntervalFromScaled (864437538067544107/500000000000000000:ℚ) (22173690594394,22198900953803)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895), powerIntervalFromScaled (60901726791/34263296000:ℚ) (35242201186382,35445493783656)⟩,⟨powerIntervalFromScaled (1442897570304417269/1000000000000000000:ℚ) (17045717076851,17058693928257), powerIntervalFromScaled (1508755830677865943/1000000000000000000:ℚ) (18189024104668,18204557672958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807), powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526)⟩,⟨powerIntervalFromScaled (1419731207854217269/1000000000000000000:ℚ) (16649098892290,16661214068410), powerIntervalFromScaled (1487205761664865943/1000000000000000000:ℚ) (17812363151961,17827042733619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12492594197/6852659200:ℚ) (37250985160460,37475350017371), powerIntervalFromScaled (250779389793/137053184000:ℚ) (37554496088646,37782088942084)⟩,⟨powerIntervalFromScaled (1671161263109217269/1000000000000000000:ℚ) (21105242290287,21127748964123), powerIntervalFromScaled (1742415346520665943/1000000000000000000:ℚ) (22426737044818,22452598655800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (35242201186382,35445493783656), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087)⟩,⟨powerIntervalFromScaled (1452857200400278687/1000000000000000000:ℚ) (17217124725077,17230478071686), powerIntervalFromScaled (1519230896330995739/1000000000000000000:ℚ) (18372998917102,18388953672868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910)⟩,⟨powerIntervalFromScaled (1431527826481378687/1000000000000000000:ℚ) (16850697517165,16863249009097), powerIntervalFromScaled (1499553222413295739/1000000000000000000:ℚ) (18027875872885,18043042697972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250779389793/137053184000:ℚ) (37554496088646,37782088942084), powerIntervalFromScaled (125853447823/68526592000:ℚ) (37859345776359,38090192259691)⟩,⟨powerIntervalFromScaled (1684086690626678687/1000000000000000000:ℚ) (21343093775705,21366195766843), powerIntervalFromScaled (1755913890991395739/1000000000000000000:ℚ) (22679894986306,22706412223278)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087), powerIntervalFromScaled (10823793191/6046464000:ℚ) (35793391531907,36002414791360)⟩,⟨powerIntervalFromScaled (1462756328938270353/1000000000000000000:ℚ) (17388021208953,17401752357559), powerIntervalFromScaled (764822942766615417/500000000000000000:ℚ) (18556491145336,18572868608217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621)⟩,⟨powerIntervalFromScaled (1443280891515570353/1000000000000000000:ℚ) (17052304205453,17065295480037), powerIntervalFromScaled (755928944879665417/500000000000000000:ℚ) (18243445617980,18259103501578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/68526592000:ℚ) (37859345776359,38090192259691), powerIntervalFromScaled (14860847147/8061952000:ℚ) (38165535162958,38399660977944)⟩,⟨powerIntervalFromScaled (1696969370732270353/1000000000000000000:ℚ) (21580985752085,21604686954749), powerIntervalFromScaled (884685252095815417/500000000000000000:ℚ) (22933148573997,22960325729762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (35793391531907,36002414791360), powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270)⟩,⟨powerIntervalFromScaled (1472594750831758111/1000000000000000000:ℚ) (17558391346001,17572501524043), powerIntervalFromScaled (770000289009838249/500000000000000000:ℚ) (18739484906197,18756286512447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178)⟩,⟨powerIntervalFromScaled (1454990215913258111/1000000000000000000:ℚ) (17253904058642,17267338509526), powerIntervalFromScaled (762059781355238249/500000000000000000:ℚ) (18459056922258,18475209603233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14860847147/8061952000:ℚ) (38165535162958,38399660977944), powerIntervalFromScaled (31695238419/17131648000:ℚ) (38473065185004,38710496101628)⟩,⟨powerIntervalFromScaled (1709809113936858111/1000000000000000000:ℚ) (21818903073866,21843207303943), powerIntervalFromScaled (891392491277738249/500000000000000000:ℚ) (23186482081626,23214323367578)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270), powerIntervalFromScaled (185303788121/102789888000:ℚ) (36349233005546,36564074943249)⟩,⟨powerIntervalFromScaled (1482372262691593717/1000000000000000000:ℚ) (17728220090339,17742710446320), powerIntervalFromScaled (387573688835919103/250000000000000000:ℚ) (18921964452938,18939191555825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178), powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981)⟩,⟨powerIntervalFromScaled (1466655614257193717/1000000000000000000:ℚ) (17455482305308,17469363253185), powerIntervalFromScaled (384084510504219103/250000000000000000:ℚ) (18674694447107,18691345588326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31695238419/17131648000:ℚ) (38473065185004,38710496101628), powerIntervalFromScaled (50897882641/27410636800:ℚ) (38781936776278,39022698632581)⟩,⟨powerIntervalFromScaled (1722605732393993717/1000000000000000000:ℚ) (22056830712748,22081741708018), powerIntervalFromScaled (449039281069219103/250000000000000000:ℚ) (23439879899781,23468389446112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (36349233005546,36564074943249), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379)⟩,⟨powerIntervalFromScaled (74604433140010491/50000000000000000:ℚ) (17897492531094,17912364134998), powerIntervalFromScaled (1560528200846650117/1000000000000000000:ℚ) (19103914173642,19121568043850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333)⟩,⟨powerIntervalFromScaled (73913845136475491/50000000000000000:ℚ) (17657024299071,17671354991909), powerIntervalFromScaled (1548513130142050117/1000000000000000000:ℚ) (18890342978284,18907496166831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50897882641/27410636800:ℚ) (38781936776278,39022698632581), powerIntervalFromScaled (127708459529/68526592000:ℚ) (39092150867796,39336269569714)⟩,⟨powerIntervalFromScaled (86767951993670491/50000000000000000:ℚ) (22294753755983,22320275176348), powerIntervalFromScaled (1809486729280150117/1000000000000000000:ℚ) (23693326534215,23722508390123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379), powerIntervalFromScaled (12440206133/6852659200:ℚ) (36909731829709,37130480913410)⟩,⟨powerIntervalFromScaled (37543593777078139/25000000000000000:ℚ) (18066193890807,18081447734522), powerIntervalFromScaled (1570700699630234767/1000000000000000000:ℚ) (19285318589695,19303400415731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461)⟩,⟨powerIntervalFromScaled (37246347477133139/25000000000000000:ℚ) (17858515516602,17873299129890), powerIntervalFromScaled (1560644631235334767/1000000000000000000:ℚ) (19105987423984,19123646171377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127708459529/68526592000:ℚ) (39092150867796,39336269569714), powerIntervalFromScaled (256344424911/137053184000:ℚ) (39403708387831,39651209909031)⟩,⟨powerIntervalFromScaled (43701721293335639/25000000000000000:ℚ) (22532657404686,22558792832402), powerIntervalFromScaled (1822773599192334767/1000000000000000000:ℚ) (23946806604214,23976664738116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (36909731829709,37130480913410), powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774)⟩,⟨powerIntervalFromScaled (377834332271083271/250000000000000000:ℚ) (18234309523939,18249946521679), powerIntervalFromScaled (790406019264013441/500000000000000000:ℚ) (19466162354294,19484673242892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461), powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533)⟩,⟨powerIntervalFromScaled (375346605656933271/250000000000000000:ℚ) (18059941555719,18075181192698), powerIntervalFromScaled (786366175551963441/500000000000000000:ℚ) (19321612812952,19339780555363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256344424911/137053184000:ℚ) (39403708387831,39651209909031), powerIntervalFromScaled (64317982691/34263296000:ℚ) (39716610261929,39967520643644)⟩,⟨powerIntervalFromScaled (440183746224133271/250000000000000000:ℚ) (22770526972242,22797279912150), powerIntervalFromScaled (918008768657513441/500000000000000000:ℚ) (24200304841003,24230843140747)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37759226123091,37989002785718)⟩,⟨powerIntervalFromScaled (751011358751925261/500000000000000000:ℚ) (18071075560555,18086340498692), powerIntervalFromScaled (1619598350789675177/1000000000000000000:ℚ) (20164732910186,20184923572892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031)⟩,⟨powerIntervalFromScaled (747013905873075261/500000000000000000:ℚ) (17931335172554,17946283274700), powerIntervalFromScaled (1615523636820975177/1000000000000000000:ℚ) (20090983073424,20110994742595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/34263296000:ℚ) (39716610261929,39967520643644), powerIntervalFromScaled (25912694247/13705318400:ℚ) (40346450760975,40604257256880)⟩,⟨powerIntervalFromScaled (877255387693825261/500000000000000000:ℚ) (22653538974938,22679987766056), powerIntervalFromScaled (1881123797905875177/1000000000000000000:ℚ) (25069896982076,25102797131239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37759226123091,37989002785718), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (760271306154437231/500000000000000000:ℚ) (18396077469865,18412085247642), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (758255471917737231/500000000000000000:ℚ) (18325172474880,18341017483440), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25912694247/13705318400:ℚ) (40346450760975,40604257256880), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (889632538048637231/500000000000000000:ℚ) (23119924225951,23147590640873), powerIntervalFromScaled (381534007500131943/200000000000000000:ℚ) (25586138106851,25620460904143)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T10Pack4Fast.wy smallRowParametersB9T10Pack4Fast.wz smallRowParametersB9T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5316575273129/8000000000000:ℚ),(5063799273129/8000000000000:ℚ),(52701/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (371798021/2141456000:ℚ) (212380882109,216132183554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (212380882109,216132183554), powerIntervalFromScaled (3714001811/12848736000:ℚ) (651868134345,660009116921)⟩,⟨powerIntervalFromScaled (115276224367265771/250000000000000000:ℚ) (3238050608507,3243257511947), powerIntervalFromScaled (352734545141647427/500000000000000000:ℚ) (6015751081316,6020108925810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104)⟩,⟨powerIntervalFromScaled (110470811137690771/250000000000000000:ℚ) (3043319187310,3048482358252), powerIntervalFromScaled (346085649627347427/500000000000000000:ℚ) (5851291780232,5855761767929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (651868134345,660009116921), powerIntervalFromScaled (2970405769/8565824000:ℚ) (972977040663,983336423434)⟩,⟨powerIntervalFromScaled (313242233233129513/500000000000000000:ℚ) (5060288615606,5065202476320), powerIntervalFromScaled (186119907856385317/250000000000000000:ℚ) (6506360552323,6510346476814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072)⟩,⟨powerIntervalFromScaled (302686541501229513/500000000000000000:ℚ) (4813824787329,4818842154237), powerIntervalFromScaled (181349194017535317/250000000000000000:ℚ) (6264862175430,6269038015258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/8565824000:ℚ) (972977040663,983336423434), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (670068057961794803/1000000000000000000:ℚ) (5581117428178,5585757266583), powerIntervalFromScaled (784964504752996209/1000000000000000000:ℚ) (7028074052164,7031606726049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (763970522169896209/1000000000000000000:ℚ) (6755957704375,6759733935703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (746084821626996209/1000000000000000000:ℚ) (6526804842031,6530774096347)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (7424025223/17131648000:ℚ) (1588724715214,1602065428714)⟩,⟨powerIntervalFromScaled (180087145165166113/250000000000000000:ℚ) (6201456640754,6205680166502), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695)⟩,⟨powerIntervalFromScaled (174454076715641113/250000000000000000:ℚ) (5920931333757,5925354627828), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (7424025223/17131648000:ℚ) (1588724715214,1602065428714), powerIntervalFromScaled (698684981/1511616000:ℚ) (1830829243260,1845013046014)⟩,⟨powerIntervalFromScaled (728627522751618721/1000000000000000000:ℚ) (6305546433837,6309691194106), powerIntervalFromScaled (196465929895212687/250000000000000000:ℚ) (7039804372852,7043326206054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (706021980520018721/1000000000000000000:ℚ) (6022619789215,6026972809496), powerIntervalFromScaled (190852538227387687/250000000000000000:ℚ) (6748740675426,6752523156663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (674859975756518721/1000000000000000000:ℚ) (5639349972789,5643954746486), powerIntervalFromScaled (183998414933537687/250000000000000000:ℚ) (6398614982986,6402687244676)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1830829243260,1845013046014), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2091775293070,2106704374661)⟩,⟨powerIntervalFromScaled (146509408985618619/200000000000000000:ℚ) (6355015007267,6359121474173), powerIntervalFromScaled (789176966507296449/1000000000000000000:ℚ) (7083078791559,7086560391995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (142015360722998619/200000000000000000:ℚ) (6073068979704,6077386226167), powerIntervalFromScaled (766636717648696449/1000000000000000000:ℚ) (6790328893667,6794075209314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (134999531885098619/200000000000000000:ℚ) (5641025936466,5645629688263), powerIntervalFromScaled (735546498171596449/1000000000000000000:ℚ) (6392953076582,6397029804132)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2091775293070,2106704374661), powerIntervalFromScaled (51960219763/102789888000:ℚ) (2229386105209,2244647165023)⟩,⟨powerIntervalFromScaled (746388755915940109/1000000000000000000:ℚ) (6530678123667,6534644209447), powerIntervalFromScaled (775931421696677007/1000000000000000000:ℚ) (6910577815346,6914217528887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323)⟩,⟨powerIntervalFromScaled (724065795785940109/1000000000000000000:ℚ) (6248125389509,6252313905849), powerIntervalFromScaled (753513263733677007/1000000000000000000:ℚ) (6621677501911,6625568208770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (51960219763/102789888000:ℚ) (2229386105209,2244647165023), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2371792595038,2387356461018)⟩,⟨powerIntervalFromScaled (186256678394779523/250000000000000000:ℚ) (6513326132087,6517306387136), powerIntervalFromScaled (96802143894227571/125000000000000000:ℚ) (6890942067384,6894599393134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (180726209934554523/250000000000000000:ℚ) (6233538086865,6237737599633), powerIntervalFromScaled (94017478198315071/125000000000000000:ℚ) (6604104256611,6608009659668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2371792595038,2387356461018), powerIntervalFromScaled (54926647133/102789888000:ℚ) (2519021836758,2534857823111)⟩,⟨powerIntervalFromScaled (742585333233478621/1000000000000000000:ℚ) (6482259958917,6486265417432), powerIntervalFromScaled (6029890323554491/7812500000000000:ℚ) (6857382425087,6861069667494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274)⟩,⟨powerIntervalFromScaled (679288426417178621/1000000000000000000:ℚ) (5693333735028,5697905237355), powerIntervalFromScaled (22204469977683589/31250000000000000:ℚ) (6078878229427,6083191318110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (54926647133/102789888000:ℚ) (2519021836758,2534857823111), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2671100309839,2687176243350)⟩,⟨powerIntervalFromScaled (739066753435684417/1000000000000000000:ℚ) (6437568598901,6441609942689), powerIntervalFromScaled (768160209309462577/1000000000000000000:ℚ) (6809993478022,6813722566715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (673834921331384417/1000000000000000000:ℚ) (5626877338333,5631489694788), powerIntervalFromScaled (704938151710862577/1000000000000000000:ℚ) (6009157398173,6013519863212)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2671100309839,2687176243350), powerIntervalFromScaled (14844072047/25697472000:ℚ) (2989908063925,3006361547331)⟩,⟨powerIntervalFromScaled (71827078873481873/100000000000000000:ℚ) (6175418295389,6179661137179), powerIntervalFromScaled (77331101373273903/100000000000000000:ℚ) (6876609710860,6880279841683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (69750141594141873/100000000000000000:ℚ) (5917039889008,5921465823204), powerIntervalFromScaled (75178205610443903/100000000000000000:ℚ) (6599528972948,6603438191319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (2989908063925,3006361547331), powerIntervalFromScaled (10390452593/17131648000:ℚ) (3328416835255,3345101937084)⟩,⟨powerIntervalFromScaled (176222463774444511/250000000000000000:ℚ) (6008557718933,6012920603688), powerIntervalFromScaled (189871324335115939/250000000000000000:ℚ) (6698260075297,6702085964598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763)⟩,⟨powerIntervalFromScaled (157956987382469511/250000000000000000:ℚ) (5123279771734,5128164401037), powerIntervalFromScaled (172596695972865939/250000000000000000:ℚ) (5829330927510,5833815395943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (10390452593/17131648000:ℚ) (3328416835255,3345101937084), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (42952161277480551/62500000000000000:ℚ) (5790602156458,5795111874846), powerIntervalFromScaled (741433991009415623/1000000000000000000:ℚ) (6467625479676,6471642737514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (38137861788461801/62500000000000000:ℚ) (4869902949192,4874898312481), powerIntervalFromScaled (668370527897415623/1000000000000000000:ℚ) (5560534132834,5565186158958)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (379504014138462769/500000000000000000:ℚ) (6692129656182,6695960780205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (370244140169612769/500000000000000000:ℚ) (6455612500946,6459639409243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (685381799450215623/1000000000000000000:ℚ) (5767876216973,5772400580401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (598007588242115623/1000000000000000000:ℚ) (4728749208160,4733798176248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (867009272317015623/1000000000000000000:ℚ) (8123142669611,8125549040936)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (11869687879/8565824000:ℚ) (20429495096879,20496246473419)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (676506856161196209/1000000000000000000:ℚ) (5659406964725,5663999462402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085)⟩,⟨powerIntervalFromScaled (326910422939894803/1000000000000000000:ℚ) (1962034969176,1966593370911), powerIntervalFromScaled (573167745127796209/1000000000000000000:ℚ) (4445371993779,4450510268618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (11869687879/8565824000:ℚ) (20429495096879,20496246473419), powerIntervalFromScaled (1090949333/755808000:ℚ) (22339367959426,22421507692563)⟩,⟨powerIntervalFromScaled (256193809248779513/500000000000000000:ℚ) (3775680700216,3780924477346), powerIntervalFromScaled (199109303529085317/250000000000000000:ℚ) (7178195190195,7181587040142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (204920649506929513/500000000000000000:ℚ) (2727268648328,2732322481328), powerIntervalFromScaled (168991634611085317/250000000000000000:ℚ) (5652824094596,5657420632541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22339367959426,22421507692563), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24342328779368,24441414402866)⟩,⟨powerIntervalFromScaled (609863740770982697/1000000000000000000:ℚ) (4865927173997,4870924127696), powerIntervalFromScaled (457734309390397427/500000000000000000:ℚ) (8792837777374,8794449748153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (490365129083682697/1000000000000000000:ℚ) (3541639219208,3546881346966), powerIntervalFromScaled (388343758568847427/500000000000000000:ℚ) (6920388759452,6924019643334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (808510732561182697/1000000000000000000:ℚ) (7337247715487,7340485488812), powerIntervalFromScaled (562628976018247427/500000000000000000:ℚ) (11872672701058,11875581154824)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24342328779368,24441414402866), powerIntervalFromScaled (78634195699/51394944000:ℚ) (25378935588075,25487093608356)⟩,⟨powerIntervalFromScaled (3797034726330519/5000000000000000:ℚ) (6697253538926,6701080288250), powerIntervalFromScaled (926492740314769573/1000000000000000000:ℚ) (8947493485439,8948911474081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970)⟩,⟨powerIntervalFromScaled (3108993127455519/5000000000000000:ℚ) (5005251480281,5010189967589), powerIntervalFromScaled (778110668376169573/1000000000000000000:ℚ) (6938867117377,6942481317349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (78634195699/51394944000:ℚ) (25378935588075,25487093608356), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (202404841992165771/250000000000000000:ℚ) (7351907197034,7355130520826), powerIntervalFromScaled (982649143408165429/1000000000000000000:ℚ) (9748268131000,9748622278923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (165629681479515771/250000000000000000:ℚ) (5489761552352,5494454653695), powerIntervalFromScaled (824367019029165429/1000000000000000000:ℚ) (7547784923112,7550811214435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (255561401989865771/250000000000000000:ℚ) (10325201843103,10325673362503), powerIntervalFromScaled (1201972192725465429/1000000000000000000:ℚ) (13068028296508,13073018960439)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (161718032453/102789888000:ℚ) (26977993308244,27100526180766)⟩,⟨powerIntervalFromScaled (887891418611943383/1000000000000000000:ℚ) (8409688031092,8411763755986), powerIntervalFromScaled (122937964677496549/125000000000000000:ℚ) (9760619396133,9760956381592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416)⟩,⟨powerIntervalFromScaled (731005026940743383/1000000000000000000:ℚ) (6335538628237,6339660237380), powerIntervalFromScaled (102519871535621549/125000000000000000:ℚ) (7491729307351,7494812732172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1105210713228343383/1000000000000000000:ℚ) (11566257383959,11568659132275), powerIntervalFromScaled (150652643664084049/125000000000000000:ℚ) (13119438986871,13124522816875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (161718032453/102789888000:ℚ) (26977993308244,27100526180766), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27522826987741,27650358778320)⟩,⟨powerIntervalFromScaled (114169951459874653/125000000000000000:ℚ) (8763347311848,8764995834634), powerIntervalFromScaled (1010695706764914823/1000000000000000000:ℚ) (10155951359853,10156175621934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (93933737610387153/125000000000000000:ℚ) (6595537832780,6599450375663), powerIntervalFromScaled (842213046959014823/1000000000000000000:ℚ) (7786962219637,7789738129087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (141628942324562153/125000000000000000:ℚ) (11992161067197,11995270193206), powerIntervalFromScaled (1234811839119014823/1000000000000000000:ℚ) (13590564783572,13596515656233)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27522826987741,27650358778320), powerIntervalFromScaled (54894819941/34263296000:ℚ) (28073585064370,28206220645783)⟩,⟨powerIntervalFromScaled (117341824873869023/125000000000000000:ℚ) (9120219738115,9121416584860), powerIntervalFromScaled (1037801598834304101/1000000000000000000:ℚ) (10554533273429,10555346135858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036)⟩,⟨powerIntervalFromScaled (96470965536031523/125000000000000000:ℚ) (6856628760666,6860316672244), powerIntervalFromScaled (864105559159604101/1000000000000000000:ℚ) (8083545129025,8085996072065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (54894819941/34263296000:ℚ) (28073585064370,28206220645783), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28630277730849,28768122702753)⟩,⟨powerIntervalFromScaled (964014826485141411/1000000000000000000:ℚ) (9480167322420,9480888468366), powerIntervalFromScaled (1064819695772531581/1000000000000000000:ℚ) (10956561777202,10957990123055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (791896783444041411/1000000000000000000:ℚ) (7118664473321,7122112707194), powerIntervalFromScaled (885834641222431581/1000000000000000000:ℚ) (8381326867860,8383435946363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1188404079698041411/1000000000000000000:ℚ) (12854013166048,12858619113305), powerIntervalFromScaled (1293746059712531581/1000000000000000000:ℚ) (14544189112171,14551965658195)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28630277730849,28768122702753), powerIntervalFromScaled (167650887193/102789888000:ℚ) (29192915105810,29336075790431)⟩,⟨powerIntervalFromScaled (989198773242174201/1000000000000000000:ℚ) (9843055812825,9843277682127), powerIntervalFromScaled (545874168087720529/500000000000000000:ℚ) (11361900074338,11363970316917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489)⟩,⟨powerIntervalFromScaled (811855399173474201/1000000000000000000:ℚ) (7381502117627,7384696143641), powerIntervalFromScaled (453699231690620529/500000000000000000:ℚ) (8680160146792,8681911013381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1215952662568274201/1000000000000000000:ℚ) (13289699270749,13295093695250), powerIntervalFromScaled (661543085480470529/500000000000000000:ℚ) (15026417873035,15035152044676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (167650887193/102789888000:ℚ) (29192915105810,29336075790431), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29761507234982,29910090672874)⟩,⟨powerIntervalFromScaled (1014284950203495951/1000000000000000000:ℚ) (10208453929270,10208754464005), powerIntervalFromScaled (279646473416122793/250000000000000000:ℚ) (11770414708126,11773152791119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (831641925525395951/1000000000000000000:ℚ) (7645002689441,7647928491052), powerIntervalFromScaled (232198808078972793/250000000000000000:ℚ) (8979901341586,8981278197254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1243407419800195951/1000000000000000000:ℚ) (13728388802010,13734597771916), powerIntervalFromScaled (338084849149997793/250000000000000000:ℚ) (15512082624573,15521803611636)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29761507234982,29910090672874), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30336064092365,30490178038221)⟩,⟨powerIntervalFromScaled (16238623421222259/15625000000000000:ℚ) (10576290211128,10577135829453), powerIntervalFromScaled (286332693885050219/250000000000000000:ℚ) (12181975372355,12185406770151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (26601710891791393/31250000000000000:ℚ) (7909030819551,7911674890981), powerIntervalFromScaled (237505797444800219/250000000000000000:ℚ) (9280410299310,9281397890842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (19855732268403509/15625000000000000:ℚ) (14169957770361,14177006872785), powerIntervalFromScaled (345376028739100219/250000000000000000:ℚ) (16001055427047,16011791917848)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30336064092365,30490178038221), powerIntervalFromScaled (114239280937/68526592000:ℚ) (30625582391675,30782502221563)⟩,⟨powerIntervalFromScaled (1080530179134391811/1000000000000000000:ℚ) (11192481926222,11194281319871), powerIntervalFromScaled (1142596793678143821/1000000000000000000:ℚ) (12139701314700,12143060570216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838)⟩,⟨powerIntervalFromScaled (887064273600591811/1000000000000000000:ℚ) (8398278813731,8400367972611), powerIntervalFromScaled (944502143405643821/1000000000000000000:ℚ) (9201954742175,9203045315265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1314401530957891811/1000000000000000000:ℚ) (14883166989614,14891614346146), powerIntervalFromScaled (1379981605526743821/1000000000000000000:ℚ) (15975412067461,15986094765209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (114239280937/68526592000:ℚ) (30625582391675,30782502221563), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30916595581356,31076348499888)⟩,⟨powerIntervalFromScaled (1093110020529890937/1000000000000000000:ℚ) (11382518487318,11384621940096), powerIntervalFromScaled (72233372384617529/62500000000000000:ℚ) (12343253117906,12346961662031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (896891703580790937/1000000000000000000:ℚ) (8534146643282,8536074397653), powerIntervalFromScaled (59677071746505029/62500000000000000:ℚ) (9348931048860,9349827926957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1328171015085890937/1000000000000000000:ℚ) (15110489833942,15119393243859), powerIntervalFromScaled (87145704615873779/62500000000000000:ℚ) (16217610403025,16228803503770)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30916595581356,31076348499888), powerIntervalFromScaled (345684270181/205579776000:ℚ) (31209104888484,31371718188389)⟩,⟨powerIntervalFromScaled (138208058779316371/125000000000000000:ℚ) (11573165170781,11575578215503), powerIntervalFromScaled (1168846861553361673/1000000000000000000:ℚ) (12547480545721,12551544360026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535)⟩,⟨powerIntervalFromScaled (113334378409153871/125000000000000000:ℚ) (8670081612508,8671844801710), powerIntervalFromScaled (965120775667961673/1000000000000000000:ℚ) (9496013617676,9496713368977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (167739508711978871/125000000000000000:ℚ) (15338480290914,15347846005023), powerIntervalFromScaled (1408657709026161673/1000000000000000000:ℚ) (16460549503959,16472259764897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (345684270181/205579776000:ℚ) (31209104888484,31371718188389), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31503111535860,31668612597732)⟩,⟨powerIntervalFromScaled (1118193355347202219/1000000000000000000:ℚ) (11764407161647,11767135274925), powerIntervalFromScaled (590967658939016451/500000000000000000:ℚ) (12752368420425,12756793428584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (916414052856502219/1000000000000000000:ℚ) (8806067958406,8807663485247), powerIntervalFromScaled (487682410174466451/500000000000000000:ℚ) (9643186182816,9643685441850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1355636518582502219/1000000000000000000:ℚ) (15567123736099,15576957944963), powerIntervalFromScaled (711480360786666451/500000000000000000:ℚ) (16704214348745,16716448465175)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31503111535860,31668612597732), powerIntervalFromScaled (348650697551/205579776000:ℚ) (31798616742038,31967033034092)⟩,⟨powerIntervalFromScaled (1130696504650781761/1000000000000000000:ℚ) (11956229810150,11959278412461), powerIntervalFromScaled (1194999142937649447/1000000000000000000:ℚ) (12957901726250,12962693794094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202)⟩,⟨powerIntervalFromScaled (926108590271281761/1000000000000000000:ℚ) (8942090102988,8943514933525), powerIntervalFromScaled (985565077648649447/1000000000000000000:ℚ) (9790432660091,9790728127524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1369332187250081761/1000000000000000000:ℚ) (15796405686985,15806714521007), powerIntervalFromScaled (1437240123860249447/1000000000000000000:ℚ) (16948590055875,16961354661252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (348650697551/205579776000:ℚ) (31798616742038,31967033034092), powerIntervalFromScaled (87533477809/51394944000:ℚ) (32095621721368,32266980799187)⟩,⟨powerIntervalFromScaled (114317374858121549/100000000000000000:ℚ) (12148618627463,12151993083225), powerIntervalFromScaled (604019077158344107/500000000000000000:ℚ) (13164065605292,13169230540862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (93575845118871549/100000000000000000:ℚ) (9078132648948,9079383812270), powerIntervalFromScaled (497860672542294107/500000000000000000:ℚ) (9937737142777,9937825585209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (138300290288131549/100000000000000000:ℚ) (16026311799779,16037101329277), powerIntervalFromScaled (725747865026044107/500000000000000000:ℚ) (17193661880712,17206963546707)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (32095621721368,32266980799187), powerIntervalFromScaled (117205708307/68526592000:ℚ) (32394127684020,32568457190314)⟩,⟨powerIntervalFromScaled (1155624919200017269/1000000000000000000:ℚ) (12341559281660,12345264899306), powerIntervalFromScaled (1221052171343665943/1000000000000000000:ℚ) (13370845353608,13376388907211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863)⟩,⟨powerIntervalFromScaled (945363448981617269/1000000000000000000:ℚ) (9214180375546,9215254963550), powerIntervalFromScaled (1005833421998565943/1000000000000000000:ℚ) (10084962147421,10085083897671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1396648494308317269/1000000000000000000:ℚ) (16256827866327,16268104101620), powerIntervalFromScaled (1465727356083965943/1000000000000000000:ℚ) (17439415212525,17453260449087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (117205708307/68526592000:ℚ) (32394127684020,32568457190314), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32694135836017,32871463500380)⟩,⟨powerIntervalFromScaled (1168049850164078687/1000000000000000000:ℚ) (12535037593780,12539079625842), powerIntervalFromScaled (1234041015060295739/1000000000000000000:ℚ) (13578226417460,13584154281730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (954923398694078687/1000000000000000000:ℚ) (9350218234627,9351113401786), powerIntervalFromScaled (1015901109525295739/1000000000000000000:ℚ) (10232122316186,10232457361270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1410268791983478687/1000000000000000000:ℚ) (16487939811136,16499708702632), powerIntervalFromScaled (1479934819629295739/1000000000000000000:ℚ) (17685835571591,17700230827010)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32694135836017,32871463500380), powerIntervalFromScaled (354583552291/205579776000:ℚ) (32995647379272,33176001017934)⟩,⟨powerIntervalFromScaled (1180448376698070353/1000000000000000000:ℚ) (12729039534087,12733423177274), powerIntervalFromScaled (623502254095315417/500000000000000000:ℚ) (13786194389688,13792512199649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638)⟩,⟨powerIntervalFromScaled (964438117013370353/1000000000000000000:ℚ) (9486231346818,9486944309959), powerIntervalFromScaled (512962105280515417/500000000000000000:ℚ) (10379290759358,10379842136131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1423863627951070353/1000000000000000000:ℚ) (16719633688512,16731901126791), powerIntervalFromScaled (747058970034665417/500000000000000000:ℚ) (17932908606405,17947860267380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (354583552291/205579776000:ℚ) (32995647379272,33176001017934), powerIntervalFromScaled (14836115249/8565824000:ℚ) (33298663511612,33482071027205)⟩,⟨powerIntervalFromScaled (1192820335568258111/1000000000000000000:ℚ) (12923551218477,12928281613759), powerIntervalFromScaled (629971237556588249/500000000000000000:ℚ) (13994735006264,14001448339397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (973907422242558111/1000000000000000000:ℚ) (9622204997894,9622733035955), powerIntervalFromScaled (517951264867338249/500000000000000000:ℚ) (10526452307135,10527222987369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1437432835820458111/1000000000000000000:ℚ) (16951895679797,16964667495704), powerIntervalFromScaled (754138269232088249/500000000000000000:ℚ) (18180620091004,18196134482708)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (33298663511612,33482071027205), powerIntervalFromScaled (357549979661/205579776000:ℚ) (33603185426815,33789674808130)⟩,⟨powerIntervalFromScaled (1205165565054793717/1000000000000000000:ℚ) (13118558904996,13123641137696), powerIntervalFromScaled (318213685457944103/250000000000000000:ℚ) (14203834142946,14210948519254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (983331134272593717/1000000000000000000:ℚ) (9758124635253,9758465089052), powerIntervalFromScaled (261458968344469103/250000000000000000:ℚ) (10673591948677,10674584839278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1450976250738693717/1000000000000000000:ℚ) (17184712090696,17197994055428), powerIntervalFromScaled (380602609380994103/250000000000000000:ℚ) (18428955922367,18445039308521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (357549979661/205579776000:ℚ) (33603185426815,33789674808130), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33909214314636,34098813636390)⟩,⟨powerIntervalFromScaled (60874195246355491/50000000000000000:ℚ) (13314048990535,13319488090413), powerIntervalFromScaled (1285741135947750117/1000000000000000000:ℚ) (14413477812060,14420998694144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (49635453727845491/50000000000000000:ℚ) (9893975864570,9894126136565), powerIntervalFromScaled (1055724049496950117/1000000000000000000:ℚ) (10820694828866,10821912772099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (73224685468250491/50000000000000000:ℚ) (17418069348707,17431867173912), powerIntervalFromScaled (1536519461580250117/1000000000000000000:ℚ) (18677902117903,18694560700847)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33909214314636,34098813636390), powerIntervalFromScaled (120172135677/68526592000:ℚ) (34216751360840,34409488783437)⟩,⟨powerIntervalFromScaled (30744379910435639/25000000000000000:ℚ) (13510008007602,13515808948951), powerIntervalFromScaled (1298601486632934767/1000000000000000000:ℚ) (14623652159422,14631584952549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25051026652103139/25000000000000000:ℚ) (10029702000581,10029744446546), powerIntervalFromScaled (1065566867744934767/1000000000000000000:ℚ) (10967746245189,10969192018906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (36949626246123139/25000000000000000:ℚ) (17651954000629,17666273338495), powerIntervalFromScaled (1550603436559334767/1000000000000000000:ℚ) (18927444813037,18944684733805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (34216751360840,34409488783437), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34525797747230,34721701516529)⟩,⟨powerIntervalFromScaled (310509820549358271/250000000000000000:ℚ) (13706422621262,13712590322998), powerIntervalFromScaled (655717812301763441/500000000000000000:ℚ) (14834343461357,14842693513539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (252831733338633271/250000000000000000:ℚ) (10165178654886,10165416293804), powerIntervalFromScaled (537682069697413441/500000000000000000:ℚ) (11114731644742,11116407962611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (372862527946458271/250000000000000000:ℚ) (17886352710162,17901199153517), powerIntervalFromScaled (782331094977663441/500000000000000000:ℚ) (19177570258870,19195397597265)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34525797747230,34721701516529), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34836354651679,35035453098760)⟩,⟨powerIntervalFromScaled (627138003176565417/500000000000000000:ℚ) (13903279626150,13909818951910), powerIntervalFromScaled (1324243382093875177/1000000000000000000:ℚ) (15045538121831,15054310723905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (510283251176965417/500000000000000000:ℚ) (10300542221931,10300977467897), powerIntervalFromScaled (1085115677312975177/1000000000000000000:ℚ) (11261636621346,11263546133083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (752444368115915417/500000000000000000:ℚ) (18121252255573,18136631337980), powerIntervalFromScaled (1578695550804175177/1000000000000000000:ℚ) (19428264819913,19446685594587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34836354651679,35035453098760), powerIntervalFromScaled (60827674681/34263296000:ℚ) (35148423248155,35350744789089)⟩,⟨powerIntervalFromScaled (633242607181325261/500000000000000000:ℚ) (14100565943632,14107481701872), powerIntervalFromScaled (1337024592831526619/1000000000000000000:ℚ) (15257222669693,15266423055395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (514879800265425261/500000000000000000:ℚ) (10435778969976,10436414176436), powerIntervalFromScaled (1094821295933326619/1000000000000000000:ℚ) (11408446912762,11410592204367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (759150382820675261/500000000000000000:ℚ) (18356639527465,18372556723325), powerIntervalFromScaled (1592703349657926619/1000000000000000000:ℚ) (19679514971893,19698535140428)⟩⟩])

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (35148423248155,35350744789089), powerIntervalFromScaled (731415309857/411159552000:ℚ) (35305024796708,35508968567094)⟩,⟨powerIntervalFromScaled (644100892597790297/500000000000000000:ℚ) (14453618151965,14461217366689), powerIntervalFromScaled (266783632896931943/200000000000000000:ℚ) (15205688504735,15214784358435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32892171218052,33071484930389)⟩,⟨powerIntervalFromScaled (524220544447790297/500000000000000000:ℚ) (10712287737810,10713339549865), powerIntervalFromScaled (218033960162831943/200000000000000000:ℚ) (11338012763257,11340044597277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918)⟩,⟨powerIntervalFromScaled (770610537993340297/500000000000000000:ℚ) (18761091152886,18777943007329), powerIntervalFromScaled (318042116733411943/200000000000000000:ℚ) (19634729850906,19653642840282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (731415309857/411159552000:ℚ) (35305024796708,35508968567094), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35462004706752,35667577842375)⟩,⟨powerIntervalFromScaled (20223857936369831/15625000000000000:ℚ) (14553688043281,14561483234324), powerIntervalFromScaled (1340246780786295369/1000000000000000000:ℚ) (15310734765307,15320043958439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32892171218052,33071484930389), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (16453774219719831/15625000000000000:ℚ) (10780726067830,10781882578462), powerIntervalFromScaled (1094948500005495369/1000000000000000000:ℚ) (11410374983969,11412523390129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (12093346967470853/7812500000000000:ℚ) (18880323430633,18897453214548), powerIntervalFromScaled (1597153107333695369/1000000000000000000:ℚ) (19759538683231,19778750726204)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35462004706752,35667577842375), powerIntervalFromScaled (244793912409/137053184000:ℚ) (35619363123949,35826572771154)⟩,⟨powerIntervalFromScaled (81277818122027559/62500000000000000:ℚ) (14653859660540,14661852012394), powerIntervalFromScaled (1346568642453783797/1000000000000000000:ℚ) (15415894256521,15425418051234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (473955490883/274106368000:ℚ) (33175873795862,33358042264952)⟩,⟨powerIntervalFromScaled (66101895041196309/62500000000000000:ℚ) (10849126005823,10850387776681), powerIntervalFromScaled (1099715591833583797/1000000000000000000:ℚ) (11482704608971,11484970190213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462)⟩,⟨powerIntervalFromScaled (97166814712021309/62500000000000000:ℚ) (18999672159782,19017081223154), powerIntervalFromScaled (1604089120984583797/1000000000000000000:ℚ) (19884476979801,19903989515955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (244793912409/137053184000:ℚ) (35619363123949,35826572771154), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (653278156197337231/500000000000000000:ℚ) (14754131410620,14762322100880), powerIntervalFromScaled (1352883729314600351/1000000000000000000:ℚ) (15521165343349,15530904994721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (33175873795862,33358042264952), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (531103689792987231/500000000000000000:ℚ) (10917485882452,10918853467651), powerIntervalFromScaled (1104471053739200351/1000000000000000000:ℚ) (11554999913212,11557383264654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (780691463705487231/500000000000000000:ℚ) (19119135738021,19136825423444), powerIntervalFromScaled (1611018604058100351/1000000000000000000:ℚ) (20009543094543,20029357555895)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (3518156803/12848736000:ℚ) (578629444021,586173230968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (578629444021,586173230968), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1204405305383,1216048694959)⟩,⟨powerIntervalFromScaled (101375234916315771/250000000000000000:ℚ) (2685299410486,2690334921721), powerIntervalFromScaled (334422117046047427/500000000000000000:ℚ) (5566275629441,5570924266821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104)⟩,⟨powerIntervalFromScaled (110470811137690771/250000000000000000:ℚ) (3043319187310,3048482358252), powerIntervalFromScaled (346085649627347427/500000000000000000:ℚ) (5851291780232,5855761767929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1204405305383,1216048694959), powerIntervalFromScaled (22420179889/51394944000:ℚ) (1612059734512,1625488657940)⟩,⟨powerIntervalFromScaled (281134621507829513/500000000000000000:ℚ) (4322785193621,4327954220455), powerIntervalFromScaled (172306478580435317/250000000000000000:ℚ) (5815058776612,5819552592806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072)⟩,⟨powerIntervalFromScaled (302686541501229513/500000000000000000:ℚ) (4813824787329,4818842154237), powerIntervalFromScaled (181349194017535317/250000000000000000:ℚ) (6264862175430,6269038015258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (22420179889/51394944000:ℚ) (1612059734512,1625488657940), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (597814925480194803/1000000000000000000:ℚ) (4726530235309,4731579998626), powerIntervalFromScaled (721056235368096209/1000000000000000000:ℚ) (6210332621540,6214549527205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (763970522169896209/1000000000000000000:ℚ) (6755957704375,6759733935703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (746084821626996209/1000000000000000000:ℚ) (6526804842031,6530774096347)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2346916375715,2362430221701)⟩,⟨powerIntervalFromScaled (161078025340491113/250000000000000000:ℚ) (5271396011557,5276207584118), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695)⟩,⟨powerIntervalFromScaled (174454076715641113/250000000000000000:ℚ) (5920931333757,5925354627828), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2346916375715,2362430221701), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2625537052234,2641545337747)⟩,⟨powerIntervalFromScaled (648974293578318721/1000000000000000000:ℚ) (5327048173596,5331830755312), powerIntervalFromScaled (177511138382687687/250000000000000000:ℚ) (6072667211275,6076984744998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (706021980520018721/1000000000000000000:ℚ) (6022619789215,6026972809496), powerIntervalFromScaled (190852538227387687/250000000000000000:ℚ) (6748740675426,6752523156663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (674859975756518721/1000000000000000000:ℚ) (5639349972789,5643954746486), powerIntervalFromScaled (183998414933537687/250000000000000000:ℚ) (6398614982986,6402687244676)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2625537052234,2641545337747), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2921288081301,2937673963518)⟩,⟨powerIntervalFromScaled (129890017208478619/200000000000000000:ℚ) (5332737959640,5337517530579), powerIntervalFromScaled (709706185609896449/1000000000000000000:ℚ) (6068452358837,6072772903854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (142015360722998619/200000000000000000:ℚ) (6073068979704,6077386226167), powerIntervalFromScaled (766636717648696449/1000000000000000000:ℚ) (6790328893667,6794075209314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (134999531885098619/200000000000000000:ℚ) (5641025936466,5645629688263), powerIntervalFromScaled (735546498171596449/1000000000000000000:ℚ) (6392953076582,6397029804132)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2921288081301,2937673963518), powerIntervalFromScaled (24057682541/41115955200:ℚ) (3075639941916,3092167834359)⟩,⟨powerIntervalFromScaled (661636688982340109/1000000000000000000:ℚ) (5479118735128,5483817901404), powerIntervalFromScaled (692980142873577007/1000000000000000000:ℚ) (5861254206656,5865717586518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323)⟩,⟨powerIntervalFromScaled (724065795785940109/1000000000000000000:ℚ) (6248125389509,6252313905849), powerIntervalFromScaled (753513263733677007/1000000000000000000:ℚ) (6621677501911,6625568208770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (24057682541/41115955200:ℚ) (3075639941916,3092167834359), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3234336550205,3250973711561)⟩,⟨powerIntervalFromScaled (164666247131204523/250000000000000000:ℚ) (5443309355621,5448028711783), powerIntervalFromScaled (86223970935390071/125000000000000000:ℚ) (5822014210243,5826503477094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (180726209934554523/250000000000000000:ℚ) (6233538086865,6237737599633), powerIntervalFromScaled (94017478198315071/125000000000000000:ℚ) (6604104256611,6608009659668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3234336550205,3250973711561), powerIntervalFromScaled (125853447823/205579776000:ℚ) (3397397824697,3414110372997)⟩,⟨powerIntervalFromScaled (654660078244878621/1000000000000000000:ℚ) (5395166281123,5399912251984), powerIntervalFromScaled (21424111434321089/31250000000000000:ℚ) (5770202576386,5774725446512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274)⟩,⟨powerIntervalFromScaled (679288426417178621/1000000000000000000:ℚ) (5693333735028,5697905237355), powerIntervalFromScaled (22204469977683589/31250000000000000:ℚ) (6078878229427,6083191318110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (125853447823/205579776000:ℚ) (3397397824697,3414110372997), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3564843326794,3581596255691)⟩,⟨powerIntervalFromScaled (649624752201584417/1000000000000000000:ℚ) (5334827190676,5339605653917), powerIntervalFromScaled (680322610515562577/1000000000000000000:ℚ) (5705963862693,5710527475323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (673834921331384417/1000000000000000000:ℚ) (5626877338333,5631489694788), powerIntervalFromScaled (704938151710862577/1000000000000000000:ℚ) (6009157398173,6013519863212)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3564843326794,3581596255691), powerIntervalFromScaled (15788353/24185856:ℚ) (3912963557467,3929687809039)⟩,⟨powerIntervalFromScaled (62593816256401873/100000000000000000:ℚ) (5053862339734,5058779120053), powerIntervalFromScaled (68393671203723903/100000000000000000:ℚ) (5750170445280,5754706130310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (69750141594141873/100000000000000000:ℚ) (5917039889008,5921465823204), powerIntervalFromScaled (75178205610443903/100000000000000000:ℚ) (6599528972948,6603438191319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3912963557467,3929687809039), powerIntervalFromScaled (69883017809/102789888000:ℚ) (4278847105746,4295389544876)⟩,⟨powerIntervalFromScaled (152465273579644511/250000000000000000:ℚ) (4865896417065,4870893383050), powerIntervalFromScaled (166794936996565939/250000000000000000:ℚ) (5546109640411,5550770142883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763)⟩,⟨powerIntervalFromScaled (157956987382469511/250000000000000000:ℚ) (5123279771734,5128164401037), powerIntervalFromScaled (172596695972865939/250000000000000000:ℚ) (5829330927510,5833815395943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/102789888000:ℚ) (4278847105746,4295389544876), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4662638940671,4678837969119)⟩,⟨powerIntervalFromScaled (36856795525618051/62500000000000000:ℚ) (4633464567537,4638546338598), powerIntervalFromScaled (646390963960315623/1000000000000000000:ℚ) (5296188568748,5300987328967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (38137861788461801/62500000000000000:ℚ) (4869902949192,4874898312481), powerIntervalFromScaled (668370527897415623/1000000000000000000:ℚ) (5560534132834,5565186158958)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4662638940671,4678837969119), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (330713052966562769/500000000000000000:ℚ) (5476578759502,5481279368863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (370244140169612769/500000000000000000:ℚ) (6455612500946,6459639409243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157), powerIntervalFromScaled (32078971637/25697472000:ℚ) (16254094445161,16290187357739)⟩,⟨powerIntervalFromScaled (73184306282678621/1000000000000000000:ℚ) (221762111893,222968907636), powerIntervalFromScaled (447914410308815623/1000000000000000000:ℚ) (3104011782958,3109190437538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905), powerIntervalFromScaled (10202564383/8565824000:ℚ) (14665910555265,14691577619526)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288053436487515623/1000000000000000000:ℚ) (1631763095451,1635983794726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (32078971637/25697472000:ℚ) (16254094445161,16290187357739), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (62646142012041113/250000000000000000:ℚ) (1332000048608,1335831686965), powerIntervalFromScaled (87265731474952571/125000000000000000:ℚ) (5924757494062,5929178188750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/8565824000:ℚ) (14665910555265,14691577619526), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (22941544764641113/250000000000000000:ℚ) (308334242183,309866596659), powerIntervalFromScaled (65135959422740071/125000000000000000:ℚ) (3869424055576,3874662620557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21246953209566,21320194717587)⟩,⟨powerIntervalFromScaled (502644491246094803/1000000000000000000:ℚ) (3671557987738,3676803662671), powerIntervalFromScaled (758901680577996209/1000000000000000000:ℚ) (6690763882471,6694596171629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085)⟩,⟨powerIntervalFromScaled (326910422939894803/1000000000000000000:ℚ) (1962034969176,1966593370911), powerIntervalFromScaled (573167745127796209/1000000000000000000:ℚ) (4445371993779,4450510268618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21246953209566,21320194717587), powerIntervalFromScaled (7528801351/5139494400:ℚ) (23073523314959,23161782045041)⟩,⟨powerIntervalFromScaled (297066714883129513/500000000000000000:ℚ) (4684191797907,4689256449282), powerIntervalFromScaled (217616162341035317/250000000000000000:ℚ) (8170342132333,8172695016280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (204920649506929513/500000000000000000:ℚ) (2727268648328,2732322481328), powerIntervalFromScaled (168991634611085317/250000000000000000:ℚ) (5652824094596,5657420632541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (23073523314959,23161782045041), powerIntervalFromScaled (153358544579/102789888000:ℚ) (24017572598423,24113857380408)⟩,⟨powerIntervalFromScaled (365679724029761281/500000000000000000:ℚ) (6340013467161,6344131604799), powerIntervalFromScaled (441356458267497427/500000000000000000:ℚ) (8338338446404,8340497820052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543)⟩,⟨powerIntervalFromScaled (269222650409461281/500000000000000000:ℚ) (4058590124804,4063808397326), powerIntervalFromScaled (341903857424247427/500000000000000000:ℚ) (5748590751481,5753127442846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931)⟩,⟨powerIntervalFromScaled (428295452148211281/500000000000000000:ℚ) (7981350948776,7983915644444), powerIntervalFromScaled (509167362793647427/500000000000000000:ℚ) (10267794518960,10268181724649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (24017572598423,24113857380408), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24982227147885,25086889689993)⟩,⟨powerIntervalFromScaled (777684204670682697/1000000000000000000:ℚ) (6933328243292,6936947451615), powerIntervalFromScaled (93458042633808327/100000000000000000:ℚ) (9061490518752,9062763083469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (580435684496482697/1000000000000000000:ℚ) (4527716921168,4532831826789), powerIntervalFromScaled (73125179598228327/100000000000000000:ℚ) (6338654172249,6342773364881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (912133611905982697/1000000000000000000:ℚ) (8746218310961,8747887999506), powerIntervalFromScaled (107982223088108327/100000000000000000:ℚ) (11181817103737,11183599569571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24982227147885,25086889689993), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25967557483362,26080954479193)⟩,⟨powerIntervalFromScaled (4116983910589019/5000000000000000:ℚ) (7534848728834,7537888257858), powerIntervalFromScaled (985878827398469573/1000000000000000000:ℚ) (9794972892630,9795262025980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970)⟩,⟨powerIntervalFromScaled (3108993127455519/5000000000000000:ℚ) (5005251480281,5010189967589), powerIntervalFromScaled (778110668376169573/1000000000000000000:ℚ) (6938867117377,6942481317349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25967557483362,26080954479193), powerIntervalFromScaled (1189015421/755808000:ℚ) (26973633114082,27096126184424)⟩,⟨powerIntervalFromScaled (217120389374340771/250000000000000000:ℚ) (8143243182478,8145626823087), powerIntervalFromScaled (1036590576466665429/1000000000000000000:ℚ) (10536623547399,10537409494146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (165629681479515771/250000000000000000:ℚ) (5489761552352,5494454653695), powerIntervalFromScaled (824367019029165429/1000000000000000000:ℚ) (7547784923112,7550811214435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (255561401989865771/250000000000000000:ℚ) (10325201843103,10325673362503), powerIntervalFromScaled (1201972192725465429/1000000000000000000:ℚ) (13068028296508,13073018960439)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26973633114082,27096126184424), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27484471868264,27611650107901)⟩,⟨powerIntervalFromScaled (941347354235643383/1000000000000000000:ℚ) (9157218187216,9158367056336), powerIntervalFromScaled (129327013766684049/125000000000000000:ℚ) (10507443692703,10508185879637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416)⟩,⟨powerIntervalFromScaled (731005026940743383/1000000000000000000:ℚ) (6335538628237,6339660237380), powerIntervalFromScaled (102519871535621549/125000000000000000:ℚ) (7491729307351,7494812732172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1105210713228343383/1000000000000000000:ℚ) (11566257383959,11568659132275), powerIntervalFromScaled (150652643664084049/125000000000000000:ℚ) (13119438986871,13124522816875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27484471868264,27611650107901), powerIntervalFromScaled (32897722963/20557977600:ℚ) (28000522570295,28132478206585)⟩,⟨powerIntervalFromScaled (120500933460124653/125000000000000000:ℚ) (9480061911563,9480783199701), powerIntervalFromScaled (1058907649591414823/1000000000000000000:ℚ) (10868189832082,10869481050129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (93933737610387153/125000000000000000:ℚ) (6595537832780,6599450375663), powerIntervalFromScaled (842213046959014823/1000000000000000000:ℚ) (7786962219637,7789738129087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (141628942324562153/125000000000000000:ℚ) (11992161067197,11995270193206), powerIntervalFromScaled (1234811839119014823/1000000000000000000:ℚ) (13590564783572,13596515656233)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (28000522570295,28132478206585), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28521793638459,28658619499017)⟩,⟨powerIntervalFromScaled (123313019655794023/125000000000000000:ℚ) (9804023928910,9804300426216), powerIntervalFromScaled (1083041484157704101/1000000000000000000:ℚ) (11230338866196,11232198465721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036)⟩,⟨powerIntervalFromScaled (96470965536031523/125000000000000000:ℚ) (6856628760666,6860316672244), powerIntervalFromScaled (864105559159604101/1000000000000000000:ℚ) (8083545129025,8085996072065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28521793638459,28658619499017), powerIntervalFromScaled (83635566187/51394944000:ℚ) (29048293433562,29190082942916)⟩,⟨powerIntervalFromScaled (1008835683894041411/1000000000000000000:ℚ) (10128776705627,10128961642165), powerIntervalFromScaled (1107015719788831581/1000000000000000000:ℚ) (11593743600967,11596190332818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (791896783444041411/1000000000000000000:ℚ) (7118664473321,7122112707194), powerIntervalFromScaled (885834641222431581/1000000000000000000:ℚ) (8381326867860,8383435946363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1188404079698041411/1000000000000000000:ℚ) (12854013166048,12858619113305), powerIntervalFromScaled (1293746059712531581/1000000000000000000:ℚ) (14544189112171,14551965658195)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (29048293433562,29190082942916), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29580030259801,29726877436098)⟩,⟨powerIntervalFromScaled (1031000343513474201/1000000000000000000:ℚ) (10454073321997,10454735771446), powerIntervalFromScaled (565414250371070529/500000000000000000:ℚ) (11958260053493,11961312071497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489)⟩,⟨powerIntervalFromScaled (811855399173474201/1000000000000000000:ℚ) (7381502117627,7384696143641), powerIntervalFromScaled (453699231690620529/500000000000000000:ℚ) (8680160146792,8681911013381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1215952662568274201/1000000000000000000:ℚ) (13289699270749,13295093695250), powerIntervalFromScaled (661543085480470529/500000000000000000:ℚ) (15026417873035,15035152044676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29580030259801,29726877436098), powerIntervalFromScaled (170053649933/102789888000:ℚ) (30117012365611,30269011817365)⟩,⟨powerIntervalFromScaled (1052996465602595951/1000000000000000000:ℚ) (10780054712499,10781210193053), powerIntervalFromScaled (288619502028397793/250000000000000000:ℚ) (12323747301773,12327422165392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (831641925525395951/1000000000000000000:ℚ) (7645002689441,7647928491052), powerIntervalFromScaled (232198808078972793/250000000000000000:ℚ) (8979901341586,8981278197254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1243407419800195951/1000000000000000000:ℚ) (13728388802010,13734597771916), powerIntervalFromScaled (338084849149997793/250000000000000000:ℚ) (15512082624573,15521803611636)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (30117012365611,30269011817365), powerIntervalFromScaled (682997117291/411159552000:ℚ) (30387472960950,30542084212236)⟩,⟨powerIntervalFromScaled (1090845534545319909/1000000000000000000:ℚ) (11348236434120,11350284698050), powerIntervalFromScaled (287630348235425219/250000000000000000:ℚ) (12262361262669,12265930419903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313)⟩,⟨powerIntervalFromScaled (867277871061519909/1000000000000000000:ℚ) (8126808577938,8129210808934), powerIntervalFromScaled (230927709612350219/250000000000000000:ℚ) (8908386912524,8909854313878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386)⟩,⟨powerIntervalFromScaled (1286789987702019909/1000000000000000000:ℚ) (14430583366279,14438137609809), powerIntervalFromScaled (337803334164175219/250000000000000000:ℚ) (15493298497893,15502980909109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (682997117291/411159552000:ℚ) (30387472960950,30542084212236), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30659247944499,30816494867384)⟩,⟨powerIntervalFromScaled (17216694868047259/15625000000000000:ℚ) (11515416375021,11517735163909), powerIntervalFromScaled (232413447776292781/200000000000000000:ℚ) (12441760279558,12445639586752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (856633721628149/976562500000000:ℚ) (8262494076368,8264741415419), powerIntervalFromScaled (186825594040832781/200000000000000000:ℚ) (9055101149347,9056381919095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (40643993601791393/31250000000000000:ℚ) (14656526527605,14664524141877), powerIntervalFromScaled (273121779076272781/200000000000000000:ℚ) (15733969661988,15744148775893)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30659247944499,30816494867384), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30932338331998,31092244871447)⟩,⟨powerIntervalFromScaled (1112848564347791811/1000000000000000000:ℚ) (11682704028635,11685296989218), powerIntervalFromScaled (1173571058666543821/1000000000000000000:ℚ) (12621313914218,12625507341166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838)⟩,⟨powerIntervalFromScaled (887064273600591811/1000000000000000000:ℚ) (8398278813731,8400367972611), powerIntervalFromScaled (944502143405643821/1000000000000000000:ℚ) (9201954742175,9203045315265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1314401530957891811/1000000000000000000:ℚ) (14883166989614,14891614346146), powerIntervalFromScaled (1379981605526743821/1000000000000000000:ℚ) (15975412067461,15986094765209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30932338331998,31092244871447), powerIntervalFromScaled (43209041873/25697472000:ℚ) (31206745135851,31369335309537)⟩,⟨powerIntervalFromScaled (1123785614562190937/1000000000000000000:ℚ) (11850083448001,11852954157383), powerIntervalFromScaled (74064539944923779/62500000000000000:ℚ) (12801005685515,12805517129551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (896891703580790937/1000000000000000000:ℚ) (8534146643282,8536074397653), powerIntervalFromScaled (59677071746505029/62500000000000000:ℚ) (9348931048860,9349827926957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1328171015085890937/1000000000000000000:ℚ) (15110489833942,15119393243859), powerIntervalFromScaled (87145704615873779/62500000000000000:ℚ) (16217610403025,16228803503770)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (31206745135851,31369335309537), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31482469365156,31647767263264)⟩,⟨powerIntervalFromScaled (141834928210503871/125000000000000000:ℚ) (12017538851114,12020690816983), powerIntervalFromScaled (1196451769040861673/1000000000000000000:ℚ) (12980819275274,12985652561474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535)⟩,⟨powerIntervalFromScaled (113334378409153871/125000000000000000:ℚ) (8670081612508,8671844801710), powerIntervalFromScaled (965120775667961673/1000000000000000000:ℚ) (9496013617676,9496713368977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (167739508711978871/125000000000000000:ℚ) (15338480290914,15347846005023), powerIntervalFromScaled (1408657709026161673/1000000000000000000:ℚ) (16460549503959,16472259764897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31482469365156,31647767263264), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31759512025726,31927541810757)⟩,⟨powerIntervalFromScaled (1145529803014402219/1000000000000000000:ℚ) (12185054617509,12188491278356), powerIntervalFromScaled (603914119590266451/500000000000000000:ℚ) (13160738524958,13165897406336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (916414052856502219/1000000000000000000:ℚ) (8806067958406,8807663485247), powerIntervalFromScaled (487682410174466451/500000000000000000:ℚ) (9643186182816,9643685441850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1355636518582502219/1000000000000000000:ℚ) (15567123736099,15576957944963), powerIntervalFromScaled (711480360786666451/500000000000000000:ℚ) (16704214348745,16716448465175)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31759512025726,31927541810757), powerIntervalFromScaled (139938444529/82231910400:ℚ) (32037874120112,32208660026699)⟩,⟨powerIntervalFromScaled (1156336553637381761/1000000000000000000:ℚ) (12352615284962,12356340010305), powerIntervalFromScaled (1219161842198349447/1000000000000000000:ℚ) (13340747432502,13346235590215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202)⟩,⟨powerIntervalFromScaled (926108590271281761/1000000000000000000:ℚ) (8942090102988,8943514933525), powerIntervalFromScaled (985565077648649447/1000000000000000000:ℚ) (9790432660091,9790728127524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1369332187250081761/1000000000000000000:ℚ) (15796405686985,15806714521007), powerIntervalFromScaled (1437240123860249447/1000000000000000000:ℚ) (16948590055875,16961354661252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (32037874120112,32208660026699), powerIntervalFromScaled (175618685051/102789888000:ℚ) (32317556647630,32491122982341)⟩,⟨powerIntervalFromScaled (116709948638861549/100000000000000000:ℚ) (12520205546307,12524221636918), powerIntervalFromScaled (615226186316044107/500000000000000000:ℚ) (13520830149203,13526651192753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (93575845118871549/100000000000000000:ℚ) (9078132648948,9079383812270), powerIntervalFromScaled (497860672542294107/500000000000000000:ℚ) (9937737142777,9937825585209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (138300290288131549/100000000000000000:ℚ) (16026311799779,16037101329277), powerIntervalFromScaled (725747865026044107/500000000000000000:ℚ) (17193661880712,17206963546707)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (32317556647630,32491122982341), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32598560604380,32774931745533)⟩,⟨powerIntervalFromScaled (1177818411826217269/1000000000000000000:ℚ) (12687810246401,12692120934534), powerIntervalFromScaled (1241699626865565943/1000000000000000000:ℚ) (13700970976774,13707128444222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863)⟩,⟨powerIntervalFromScaled (945363448981617269/1000000000000000000:ℚ) (9214180375546,9215254963550), powerIntervalFromScaled (1005833421998565943/1000000000000000000:ℚ) (10084962147421,10085083897671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1396648494308317269/1000000000000000000:ℚ) (16256827866327,16268104101620), powerIntervalFromScaled (1465727356083965943/1000000000000000000:ℚ) (17439415212525,17453260449087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32598560604380,32774931745533), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32880886983274,33060087380748)⟩,⟨powerIntervalFromScaled (1188493142200078687/1000000000000000000:ℚ) (12855414379160,12860022828783), powerIntervalFromScaled (1252903403097095739/1000000000000000000:ℚ) (13881154364493,13887651722664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (954923398694078687/1000000000000000000:ℚ) (9350218234627,9351113401786), powerIntervalFromScaled (1015901109525295739/1000000000000000000:ℚ) (10232122316186,10232457361270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1410268791983478687/1000000000000000000:ℚ) (16487939811136,16499708702632), powerIntervalFromScaled (1479934819629295739/1000000000000000000:ℚ) (17685835571591,17700230827010)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32880886983274,33060087380748), powerIntervalFromScaled (710822292881/411159552000:ℚ) (33164536774053,33346590949101)⟩,⟨powerIntervalFromScaled (1199123491423770353/1000000000000000000:ℚ) (13023003084732,13027912391759), powerIntervalFromScaled (632031750653665417/500000000000000000:ℚ) (14061364906423,14068205551127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638)⟩,⟨powerIntervalFromScaled (964438117013370353/1000000000000000000:ℚ) (9486231346818,9486944309959), powerIntervalFromScaled (512962105280515417/500000000000000000:ℚ) (10379290759358,10379842136131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1423863627951070353/1000000000000000000:ℚ) (16719633688512,16731901126791), powerIntervalFromScaled (747058970034665417/500000000000000000:ℚ) (17932908606405,17947860267380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (33164536774053,33346590949101), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33449510963314,33634443508380)⟩,⟨powerIntervalFromScaled (1209709275046358111/1000000000000000000:ℚ) (13190561646758,13195774839285), powerIntervalFromScaled (637589861615338249/500000000000000000:ℚ) (14241587338778,14248774595021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (973907422242558111/1000000000000000000:ℚ) (9622204997894,9622733035955), powerIntervalFromScaled (517951264867338249/500000000000000000:ℚ) (10526452307135,10527222987369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1437432835820458111/1000000000000000000:ℚ) (16951895679797,16964667495704), powerIntervalFromScaled (754138269232088249/500000000000000000:ℚ) (18180620091004,18196134482708)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33449510963314,33634443508380), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33735810534531,33923646113063)⟩,⟨powerIntervalFromScaled (1220250310224993717/1000000000000000000:ℚ) (13358075489730,13363595528274), powerIntervalFromScaled (321562968081269103/250000000000000000:ℚ) (14421806537346,14429343659555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (983331134272593717/1000000000000000000:ℚ) (9758124635253,9758465089052), powerIntervalFromScaled (261458968344469103/250000000000000000:ℚ) (10673591948677,10674584839278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1450976250738693717/1000000000000000000:ℚ) (17184712090696,17197994055428), powerIntervalFromScaled (380602609380994103/250000000000000000:ℚ) (18428955922367,18445039308521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33735810534531,33923646113063), powerIntervalFromScaled (359584922779/205579776000:ℚ) (34023436468075,34214199814344)⟩,⟨powerIntervalFromScaled (61537320784935491/50000000000000000:ℚ) (13525530176450,13531359954190), powerIntervalFromScaled (1297279753743150117/1000000000000000000:ℚ) (14602007515008,14609897687247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (49635453727845491/50000000000000000:ℚ) (9893975864570,9894126136565), powerIntervalFromScaled (1055724049496950117/1000000000000000000:ℚ) (10820694828866,10821912772099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (73224685468250491/50000000000000000:ℚ) (17418069348707,17431867173912), powerIntervalFromScaled (1536519461580250117/1000000000000000000:ℚ) (18677902117903,18694560700847)⟩⟩])

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (34023436468075,34214199814344), powerIntervalFromScaled (721952363117/411159552000:ℚ) (34312389741239,34506105660156)⟩,⟨powerIntervalFromScaled (31029935294033139/25000000000000000:ℚ) (13692911405557,13699053748577), powerIntervalFromScaled (1308263174304834767/1000000000000000000:ℚ) (14782175419352,14790421755552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25051026652103139/25000000000000000:ℚ) (10029702000581,10029744446546), powerIntervalFromScaled (1065566867744934767/1000000000000000000:ℚ) (10967746245189,10969192018906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (36949626246123139/25000000000000000:ℚ) (17651954000629,17666273338495), powerIntervalFromScaled (1550603436559334767/1000000000000000000:ℚ) (18927444813037,18944684733805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (34312389741239,34506105660156), powerIntervalFromScaled (1446687243793/822319104000:ℚ) (34457364434745,34652565963855)⟩,⟨powerIntervalFromScaled (630435099762066257/500000000000000000:ℚ) (14009726085710,14016468023243), powerIntervalFromScaled (652261034668063441/500000000000000000:ℚ) (14720730223062,14728854736928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (466535444059/274106368000:ℚ) (32049000230686,32219896531680)⟩,⟨powerIntervalFromScaled (510297006320666257/500000000000000000:ℚ) (10300946094040,10301381933409), powerIntervalFromScaled (530627563059313441/500000000000000000:ℚ) (10903252612861,10904598115811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168)⟩,⟨powerIntervalFromScaled (750358595536316257/500000000000000000:ℚ) (18048233532847,18063446574847), powerIntervalFromScaled (774209947083713441/500000000000000000:ℚ) (18888688619048,18905837942658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1446687243793/822319104000:ℚ) (34457364434745,34652565963855), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34602671328257,34799364695195)⟩,⟨powerIntervalFromScaled (316525147396983271/250000000000000000:ℚ) (14094337622538,14101241436202), powerIntervalFromScaled (10479526348663269/8000000000000000:ℚ) (14809755178064,14818056313215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (466535444059/274106368000:ℚ) (32049000230686,32219896531680), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (256316042295508271/250000000000000000:ℚ) (10369579236296,10370116245158), powerIntervalFromScaled (8528823924060869/8000000000000000:ℚ) (10975773700260,10977231992570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36871202456869,37091544212168), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (376871097950083271/250000000000000000:ℚ) (18166733080495,18182215796487), powerIntervalFromScaled (12443208328544869/8000000000000000:ℚ) (19012685727365,19030125307815)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34602671328257,34799364695195), powerIntervalFromScaled (1452252278911/822319104000:ℚ) (34748310543079,34946501984261)⟩,⟨powerIntervalFromScaled (1271319625713695883/1000000000000000000:ℚ) (14178924001474,14185990369011), powerIntervalFromScaled (1315348270643975177/1000000000000000000:ℚ) (14898762380248,14907240866384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (93678091153/54821273600:ℚ) (32328735426664,32502413126413)⟩,⟨powerIntervalFromScaled (1029922763611795883/1000000000000000000:ℚ) (10438184184712,10438822970277), powerIntervalFromScaled (1070939384859175177/1000000000000000000:ℚ) (11048272723504,11049844455371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105)⟩,⟨powerIntervalFromScaled (1514244997489695883/1000000000000000000:ℚ) (18285358833904,18301112618354), powerIntervalFromScaled (1562375803228375177/1000000000000000000:ℚ) (19136822316029,19154553638430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (1452252278911/822319104000:ℚ) (34748310543079,34946501984261), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34894282200328,35093977960938)⟩,⟨powerIntervalFromScaled (638263642969015417/500000000000000000:ℚ) (14263483478410,14270713069221), powerIntervalFromScaled (165093059630778221/125000000000000000:ℚ) (14987750027677,14996406585867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (32328735426664,32502413126413), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (517284887148265417/500000000000000000:ℚ) (10506759217493,10507500379337), powerIntervalFromScaled (134470535755940721/125000000000000000:ℚ) (11120747905362,11122433719069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (37193027567511,37416777310105), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (760499494190615417/500000000000000000:ℚ) (18404109150301,18420135390244), powerIntervalFromScaled (196168019942340721/125000000000000000:ℚ) (19261096698752,19279121240613)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34894282200328,35093977960938), powerIntervalFromScaled (1457817314029/822319104000:ℚ) (35040586420932,35241792754912)⟩,⟨powerIntervalFromScaled (640861774194793509/500000000000000000:ℚ) (14348014317184,14355407792340), powerIntervalFromScaled (1326129389413826619/1000000000000000000:ℚ) (15076716326330,15085551669025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (470245467471/274106368000:ℚ) (32609792091525,32786275571204)⟩,⟨powerIntervalFromScaled (519602589846443509/500000000000000000:ℚ) (10575302621793,10576146751878), powerIntervalFromScaled (1080577671043026619/1000000000000000000:ℚ) (11193197477497,11194998007430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600)⟩,⟨powerIntervalFromScaled (763873172401693509/500000000000000000:ℚ) (18522982393820,18539282468870), powerIntervalFromScaled (1576306088982626619/1000000000000000000:ℚ) (19385507196102,19403826427340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1457817314029/822319104000:ℚ) (35040586420932,35241792754912), powerIntervalFromScaled (365149957897/205579776000:ℚ) (35187223325633,35389946495671)⟩,⟨powerIntervalFromScaled (643454195643975261/500000000000000000:ℚ) (14432514789506,14440072801768), powerIntervalFromScaled (266300596893594527/200000000000000000:ℚ) (15165659490040,15174674321087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (32609792091525,32786275571204), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (521914479173625261/500000000000000000:ℚ) (10643812693631,10644760376314), powerIntervalFromScaled (217075903382314527/200000000000000000:ℚ) (11265619680389,11267535553049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37516372979766,37743559750600), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (767243523585675261/500000000000000000:ℚ) (18641976935432,18658552217786), powerIntervalFromScaled (316652314127234527/200000000000000000:ℚ) (19510052135453,19528667518390)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (35187223325633,35389946495671), powerIntervalFromScaled (1463382349147/822319104000:ℚ) (35334193034986,35538439312503)⟩,⟨powerIntervalFromScaled (646040896471690297/500000000000000000:ℚ) (14516983174905,14524706368737), powerIntervalFromScaled (267373047805111943/200000000000000000:ℚ) (15254577740424,15263772755080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32892171218052,33071484930389)⟩,⟨powerIntervalFromScaled (524220544447790297/500000000000000000:ℚ) (10712287737810,10713339549865), powerIntervalFromScaled (218033960162831943/200000000000000000:ℚ) (11338012763257,11340044597277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918)⟩,⟨powerIntervalFromScaled (770610537993340297/500000000000000000:ℚ) (18761091152886,18777943007329), powerIntervalFromScaled (318042116733411943/200000000000000000:ℚ) (19634729850906,19653642840282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (1463382349147/822319104000:ℚ) (35334193034986,35538439312503), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35481495669360,35687271334504)⟩,⟨powerIntervalFromScaled (10134716654339603/7812500000000000:ℚ) (14601417760651,14609306772236), powerIntervalFromScaled (1342216129999195369/1000000000000000000:ℚ) (15343469306832,15352845191783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32892171218052,33071484930389), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (16453774219719831/15625000000000000:ℚ) (10780726067830,10781882578462), powerIntervalFromScaled (1094948500005495369/1000000000000000000:ℚ) (11410374983969,11412523390129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37841239835794,38071892758918), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (12093346967470853/7812500000000000:ℚ) (18880323430633,18897453214548), powerIntervalFromScaled (1597153107333695369/1000000000000000000:ℚ) (19759538683231,19778750726204)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35481495669360,35687271334504), powerIntervalFromScaled (293789476853/164463820800:ℚ) (35629131348939,35836442690569)⟩,⟨powerIntervalFromScaled (81399636638327559/62500000000000000:ℚ) (14685816841712,14693872298968), powerIntervalFromScaled (1347555634395283797/1000000000000000000:ℚ) (15432332426268,15441889859639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (473955490883/274106368000:ℚ) (33175873795862,33358042264952)⟩,⟨powerIntervalFromScaled (66101895041196309/62500000000000000:ℚ) (10849126005823,10850387776681), powerIntervalFromScaled (1099715591833583797/1000000000000000000:ℚ) (11482704608971,11484970190213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462)⟩,⟨powerIntervalFromScaled (97166814712021309/62500000000000000:ℚ) (18999672159782,19017081223154), powerIntervalFromScaled (1604089120984583797/1000000000000000000:ℚ) (19884476979801,19903989515955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (293789476853/164463820800:ℚ) (35629131348939,35836442690569), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (653766567446837231/500000000000000000:ℚ) (14770178720671,14778401243268), powerIntervalFromScaled (1352883729314600351/1000000000000000000:ℚ) (15521165343349,15530904994721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (33175873795862,33358042264952), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (531103689792987231/500000000000000000:ℚ) (10917485882452,10918853467651), powerIntervalFromScaled (1104471053739200351/1000000000000000000:ℚ) (11554999913212,11557383264654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (38167629274112,38401777556462), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (780691463705487231/500000000000000000:ℚ) (19119135738021,19136825423444), powerIntervalFromScaled (1611018604058100351/1000000000000000000:ℚ) (20009543094543,20029357555895)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T11Pack4Fast.wy smallRowParametersB9T11Pack4Fast.wz smallRowParametersB9T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6296042273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3471634273129/8000000000000:ℚ)):ℝ)*|v|^p+(((185089/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5316575273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5063799273129/8000000000000:ℚ)):ℝ)*|v|^p+(((52701/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
