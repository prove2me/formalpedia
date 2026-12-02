-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_19_20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:25.122052+00:00
-- url     : https://prove2.me/submissions/365d8f6f-c10c-4c76-a410-45bc00a0a9a4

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

def smallRowParametersB9T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6231047273129/8000000000000:ℚ),(5448423273129/8000000000000:ℚ),(-8933/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1140572141831,1151883521647)⟩,⟨powerIntervalFromScaled (191341692841841113/250000000000000000:ℚ) (6773950595141,6777711196951), powerIntervalFromScaled (215995012758362687/250000000000000000:ℚ) (8081834959829,8084287821658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (185611286163866113/250000000000000000:ℚ) (6480477495786,6484484393964), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1140572141831,1151883521647), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1330777601408,1343033424645)⟩,⟨powerIntervalFromScaled (161782827985938619/200000000000000000:ℚ) (7342580907904,7345813429238), powerIntervalFromScaled (858202676650196449/1000000000000000000:ℚ) (8003235602806,8005776094511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679)⟩,⟨powerIntervalFromScaled (148500367765258619/200000000000000000:ℚ) (6481198329653,6485204645711), powerIntervalFromScaled (795355647304696449/1000000000000000000:ℚ) (7164000401443,7167405759874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1330777601408,1343033424645), powerIntervalFromScaled (84977728993/205579776000:ℚ) (1431905675228,1444611816889)⟩,⟨powerIntervalFromScaled (826392290729340109/1000000000000000000:ℚ) (7574810326892,7577808861148), powerIntervalFromScaled (852031190862877007/1000000000000000000:ℚ) (7919540993545,7922173587669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2109671736069,2124646269337)⟩,⟨powerIntervalFromScaled (758388845484540109/1000000000000000000:ℚ) (6684179008364,6688016909479), powerIntervalFromScaled (785859716462377007/1000000000000000000:ℚ) (7039752138302,7043274019839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208)⟩,⟨powerIntervalFromScaled (798341227397440109/1000000000000000000:ℚ) (7203205388615,7206573340405), powerIntervalFromScaled (825861636457877007/1000000000000000000:ℚ) (7567726302369,7570732125730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (84977728993/205579776000:ℚ) (1431905675228,1444611816889), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1537086759408,1550226680282)⟩,⟨powerIntervalFromScaled (207184922913179523/250000000000000000:ℚ) (7606172110925,7609138262319), powerIntervalFromScaled (106770649268990071/125000000000000000:ℚ) (7948450077383,7951050999921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2109671736069,2124646269337), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (189796178240354523/250000000000000000:ℚ) (6694398928056,6698228115295), powerIntervalFromScaled (98298573508477571/125000000000000000:ℚ) (7046654152941,7050169642985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (199713699155529523/250000000000000000:ℚ) (7209956053871,7213317533949), powerIntervalFromScaled (103277780054927571/125000000000000000:ℚ) (7572539996589,7575540867928)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1537086759408,1550226680282), powerIntervalFromScaled (90542764111/205579776000:ℚ) (1646347059040,1659902804117)⟩,⟨powerIntervalFromScaled (830080835132878621/1000000000000000000:ℚ) (7624108301236,7627055849685), powerIntervalFromScaled (13364008515280857/15625000000000000:ℚ) (7963789737107,7966373793347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512)⟩,⟨powerIntervalFromScaled (759014657093378621/1000000000000000000:ℚ) (6692214789862,6696045841245), powerIntervalFromScaled (24561060490364839/31250000000000000:ℚ) (7040981586810,7044502330542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (90542764111/205579776000:ℚ) (1646347059040,1659902804117), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1759712122547,1773664348828)⟩,⟨powerIntervalFromScaled (830417942887884417/1000000000000000000:ℚ) (7628618796638,7631561657464), powerIntervalFromScaled (855427687081262577/1000000000000000000:ℚ) (7965568454628,7968150552405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (757881595319784417/1000000000000000000:ℚ) (6677667845358,6681511286529), powerIntervalFromScaled (784558964584662577/1000000000000000000:ℚ) (7022785759022,7026323311020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩])

private theorem firstLRLRLLChecked : firstLRLRLL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (43/128:ℚ) (907337099985,917288785936)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1759712122547,1773664348828), powerIntervalFromScaled (189433080899/411159552000:ℚ) (1817941753974,1832084540760)⟩,⟨powerIntervalFromScaled (83569848939191873/100000000000000000:ℚ) (7699381425544,7702250249367), powerIntervalFromScaled (169879858063418307/200000000000000000:ℚ) (7883932467570,7886603866399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (649651937/1209292800:ℚ) (2548756786610,2564642899070)⟩,⟨powerIntervalFromScaled (76244265356091873/100000000000000000:ℚ) (6736285887136,6740079128306), powerIntervalFromScaled (155409015453678307/200000000000000000:ℚ) (6925029907939,6928656607976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (34177569139/68526592000:ℚ) (2164414729628,2179524024027)⟩,⟨powerIntervalFromScaled (80095454106521873/100000000000000000:ℚ) (7237576977547,7240911884434), powerIntervalFromScaled (163151496268838307/200000000000000000:ℚ) (7433237175666,7436379580749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (907337099985,917288785936), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (189433080899/411159552000:ℚ) (1817941753974,1832084540760), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1877206877583,1891534880558)⟩,⟨powerIntervalFromScaled (52193423302686451/62500000000000000:ℚ) (7691280880864,7694158227147), powerIntervalFromScaled (212184586539452863/250000000000000000:ℚ) (7874998072214,7877679171496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1209292800:ℚ) (2548756786610,2564642899070), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (47570622220123951/62500000000000000:ℚ) (6719398831647,6723206609499), powerIntervalFromScaled (193914210723552863/250000000000000000:ℚ) (6907016015539,6910658929727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34177569139/68526592000:ℚ) (2164414729628,2179524024027), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (49958227395511451/62500000000000000:ℚ) (7216225724801,7219581186227), powerIntervalFromScaled (203522762148102863/250000000000000000:ℚ) (7411129218668,7414293745863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (41/128:ℚ) (817076183279,826431405674)⟩ ![
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1877206877583,1891534880558), powerIntervalFromScaled (194998116017/411159552000:ℚ) (1937510517739,1952018226332)⟩,⟨powerIntervalFromScaled (417120979620506591/500000000000000000:ℚ) (7679842559214,7682731918897), powerIntervalFromScaled (847828448129510449/1000000000000000000:ℚ) (7862703608443,7865398032756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (18839906173/34263296000:ℚ) (2682557961035,2698650346685)⟩,⟨powerIntervalFromScaled (379789373602856591/500000000000000000:ℚ) (6699460624829,6703285488054), powerIntervalFromScaled (774030072997210449/1000000000000000000:ℚ) (6885925584894,6889587397392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (105499134787/205579776000:ℚ) (2304574333388,2320000271088)⟩,⟨powerIntervalFromScaled (398721877382706591/500000000000000000:ℚ) (7191413224364,7194792459425), powerIntervalFromScaled (812159640208610449/1000000000000000000:ℚ) (7385531769953,7388721793693)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (817076183279,826431405674), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (194998116017/411159552000:ℚ) (1937510517739,1952018226332), powerIntervalFromScaled (24722579197/51394944000:ℚ) (1998855663984,2013537402874)⟩,⟨powerIntervalFromScaled (416570208263074347/500000000000000000:ℚ) (7665076071001,7667980903716), powerIntervalFromScaled (84666999294273903/100000000000000000:ℚ) (7847059378527,7849770718860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/34263296000:ℚ) (2682557961035,2698650346685), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (378894737576424347/500000000000000000:ℚ) (6676485586207,6680330032339), powerIntervalFromScaled (77216524861313903/100000000000000000:ℚ) (6861773760505,6865457101538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105499134787/205579776000:ℚ) (2304574333388,2320000271088), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (397645609864974347/500000000000000000:ℚ) (7163155113738,7166561275325), powerIntervalFromScaled (80996361137783903/100000000000000000:ℚ) (7356460992117,7359679818858)⟩⟩]))

private theorem firstLRLRLRChecked : firstLRLRLR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split firstLRLRLL firstLRLRLR

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLRLLChecked firstLRLRLRChecked

private def firstLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (1998855663984,2013537402874), powerIntervalFromScaled (40112630227/82231910400:ℚ) (2061245271919,2076095202509)⟩,⟨powerIntervalFromScaled (207947632138819511/250000000000000000:ℚ) (7646992598441,7649916324716), powerIntervalFromScaled (845263394570945037/1000000000000000000:ℚ) (7828077261741,7830809067713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2820101718687,2836374483426)⟩,⟨powerIntervalFromScaled (188940650115894511/250000000000000000:ℚ) (6650489534303,6654356002568), powerIntervalFromScaled (770062866577645037/1000000000000000000:ℚ) (6834577188746,6838284627460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (108465562157/205579776000:ℚ) (2449544099247,2465256699254)⟩,⟨powerIntervalFromScaled (198218594720194511/250000000000000000:ℚ) (7131468838140,7134905004108), powerIntervalFromScaled (807503334967445037/1000000000000000000:ℚ) (7323934858113,7327185717511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (40112630227/82231910400:ℚ) (2061245271919,2076095202509), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2124682264067,2139694385921)⟩,⟨powerIntervalFromScaled (3320770782333131/4000000000000000:ℚ) (7625604899245,7628550892745), powerIntervalFromScaled (843609084788479907/1000000000000000000:ℚ) (7805770718419,7808526490526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2820101718687,2836374483426), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (3013994397291931/4000000000000000:ℚ) (6621489792357,6625380656545), powerIntervalFromScaled (767723440111679907/1000000000000000000:ℚ) (6804354023837,6808088061193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108465562157/205579776000:ℚ) (2449544099247,2465256699254), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2523841176546,2539685395194)⟩,⟨powerIntervalFromScaled (3160774378623931/4000000000000000:ℚ) (7096373660280,7099842824626), powerIntervalFromScaled (804779202055679907/1000000000000000000:ℚ) (7287973161118,7291259197219)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2124682264067,2139694385921), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2254709930571,2270027793299)⟩,⟨powerIntervalFromScaled (410889161877454619/500000000000000000:ℚ) (7513285268089,7516346792861), powerIntervalFromScaled (211501969331565939/250000000000000000:ℚ) (7838122299226,7840843283255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2523841176546,2539685395194), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (389782587892404619/500000000000000000:ℚ) (6957768559952,6961365621539), powerIntervalFromScaled (201522996519590939/250000000000000000:ℚ) (7305296497421,7308565619786)⟩⟩])

private theorem firstLRLRRLChecked : firstLRLRRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def firstLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2254709930571,2270027793299), powerIntervalFromScaled (21447573893/41115955200:ℚ) (2388961412473,2404559106894)⟩,⟨powerIntervalFromScaled (51071038414524301/62500000000000000:ℚ) (7451549239012,7454673249424), powerIntervalFromScaled (21029591514208357/25000000000000000:ℚ) (7773102646345,7775893353194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254)⟩,⟨powerIntervalFromScaled (46117969131024301/62500000000000000:ℚ) (6422612050067,6426665304829), powerIntervalFromScaled (19082686547233357/25000000000000000:ℚ) (6747418373875,6751201999028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2833187127531,2849475438401)⟩,⟨powerIntervalFromScaled (48290311342605551/62500000000000000:ℚ) (6867984363623,6871662180170), powerIntervalFromScaled (19976175922665857/25000000000000000:ℚ) (7212483486561,7215842541331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (21447573893/41115955200:ℚ) (2388961412473,2404559106894), powerIntervalFromScaled (404486717/755808000:ℚ) (2527458978905,2543309349871)⟩,⟨powerIntervalFromScaled (5071932528537437/6250000000000000:ℚ) (7376917631684,7380116207227), powerIntervalFromScaled (835379533287615623/1000000000000000000:ℚ) (7695101404971,7697974733251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (4569058659419937/6250000000000000:ℚ) (6336098634994,6340219809939), powerIntervalFromScaled (756231066962515623/1000000000000000000:ℚ) (6656495111794,6660356505362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2833187127531,2849475438401), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (2389607370197781/3125000000000000:ℚ) (6765025878914,6768794241691), powerIntervalFromScaled (790956961781815623/1000000000000000000:ℚ) (7106361665306,7109821463491)⟩⟩])

private theorem firstLRLRRRChecked : firstLRLRRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split firstLRLRRL firstLRLRRR

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split firstLRLRRLChecked firstLRLRRRChecked

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2527458978905,2543309349871), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2817279174252,2833548549479)⟩,⟨powerIntervalFromScaled (395087591694923787/500000000000000000:ℚ) (7096132819023,7099602208969), powerIntervalFromScaled (208781616690335907/250000000000000000:ℚ) (7691706076866,7694582976109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (353715134534823787/500000000000000000:ℚ) (6040126441474,6044467115604), powerIntervalFromScaled (188687561239285907/250000000000000000:ℚ) (6637517294616,6641394698031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3334026846955,3350714421979)⟩,⟨powerIntervalFromScaled (369229298069923787/500000000000000000:ℚ) (6429853898193,6433901391937), powerIntervalFromScaled (197088105803085907/250000000000000000:ℚ) (7072301637902,7075793293277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2817279174252,2833548549479), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3124339878253,3140905177071)⟩,⟨powerIntervalFromScaled (96646508275379791/125000000000000000:ℚ) (6874810012329,6878481748069), powerIntervalFromScaled (817596446427173797/1000000000000000000:ℚ) (7457658001755,7460775861590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (86040910322417291/125000000000000000:ℚ) (5804018206388,5808519219559), powerIntervalFromScaled (734900541837073797/1000000000000000000:ℚ) (6384776829357,6388859993366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3334026846955,3350714421979), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745)⟩,⟨powerIntervalFromScaled (89538935154454791/125000000000000000:ℚ) (6150896252200,6155157142270), powerIntervalFromScaled (765921679156873797/1000000000000000000:ℚ) (6781105628856,6784859996530)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3124339878253,3140905177071), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3790828744373,3807579761629)⟩,⟨powerIntervalFromScaled (89760944631286419/125000000000000000:ℚ) (6173123732201,6177368268683), powerIntervalFromScaled (100453880549295371/125000000000000000:ℚ) (7272832787356,7276133557848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (81267966034473919/125000000000000000:ℚ) (5341036322647,5345811486969), powerIntervalFromScaled (93348736064307871/125000000000000000:ℚ) (6535791184927,6539753082961)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3790828744373,3807579761629), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (374303562781462769/500000000000000000:ℚ) (6558970414547,6562913256753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9315635758077,9318638029251)⟩,⟨powerIntervalFromScaled (1958261970749/10000000000000:ℚ) (930088166371,933241141954), powerIntervalFromScaled (324050359146976213/500000000000000000:ℚ) (5316606442290,5321394526777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9315635758077,9318638029251), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14498494648165,14523107328434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110815325165058887/250000000000000000:ℚ) (3057153652535,3062320503441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (512913172278115623/1000000000000000000:ℚ) (3781323076391,3786566632786)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14498494648165,14523107328434), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17558862206783,17604058070662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (387288015885496209/1000000000000000000:ℚ) (2511433924901,2516383404755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452231979237796209/1000000000000000000:ℚ) (3147690234893,3152878983956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17558862206783,17604058070662), powerIntervalFromScaled (69242860141/51394944000:ℚ) (19209036284773,19266380048072)⟩,⟨powerIntervalFromScaled (131813165506682697/1000000000000000000:ℚ) (522532717579,524735030345), powerIntervalFromScaled (198982591650697427/500000000000000000:ℚ) (2612918937849,2617920645794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (196290611776482697/1000000000000000000:ℚ) (933302869272,936462138512), powerIntervalFromScaled (227351492055747427/500000000000000000:ℚ) (3172773946241,3177968101112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (19209036284773,19266380048072), powerIntervalFromScaled (720253777/513949440:ℚ) (20940047976777,21010835562646)⟩,⟨powerIntervalFromScaled (48157359409615771/250000000000000000:ℚ) (908054673067,911164082190), powerIntervalFromScaled (478866935743769573/1000000000000000000:ℚ) (3421324249855,3426557040102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (62234375571440771/250000000000000000:ℚ) (1319266354019,1323079471961), powerIntervalFromScaled (526367684405969573/1000000000000000000:ℚ) (3926666538143,3931900324068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (126809277695290771/250000000000000000:ℚ) (3720524596605,3725769895949), powerIntervalFromScaled (823588798457769573/1000000000000000000:ℚ) (7537408335597,7540445247864)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20940047976777,21010835562646), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21836058526695,21914067272765)⟩,⟨powerIntervalFromScaled (38695634816537153/125000000000000000:ℚ) (1812252103425,1816668066788), powerIntervalFromScaled (58107228327484049/125000000000000000:ℚ) (3276510310263,3281723844444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (44586025520312153/125000000000000000:ℚ) (2227688101884,2232459723475), powerIntervalFromScaled (63418690601334049/125000000000000000:ℚ) (3721725705039,3726970983583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192)⟩,⟨powerIntervalFromScaled (81430357034524653/125000000000000000:ℚ) (5356589269214,5361356125139), powerIntervalFromScaled (102982861745321549/125000000000000000:ℚ) (7541062542129,7544095716455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21836058526695,21914067272765), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22752504808393,22838074493478)⟩,⟨powerIntervalFromScaled (340262172717641411/1000000000000000000:ℚ) (2079840155514,2084499057171), powerIntervalFromScaled (500986983603804101/1000000000000000000:ℚ) (3653935618946,3659181201986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (382408308812541411/1000000000000000000:ℚ) (2465474558201,2470398475992), powerIntervalFromScaled (538207244203304101/1000000000000000000:ℚ) (4055976660438,4061195300270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (696237380067241411/1000000000000000000:ℚ) (5901426916863,5905863406910), powerIntervalFromScaled (874591753844404101/1000000000000000000:ℚ) (8226829403460,8229117764943)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22752504808393,22838074493478), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23689459846581,23782935378259)⟩,⟨powerIntervalFromScaled (370243920461795951/1000000000000000000:ℚ) (2352071197888,2356926767542), powerIntervalFromScaled (268217147479120529/500000000000000000:ℚ) (4036529247735,4041750545356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (407154815283795951/1000000000000000000:ℚ) (2701267545199,2706310136778), powerIntervalFromScaled (284059620260520529/500000000000000000:ℚ) (4388452627579,4393605788234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (740626256056895951/1000000000000000000:ℚ) (6457364714232,6461390216893), powerIntervalFromScaled (462478206381170529/500000000000000000:ℚ) (8925889928690,8927335244425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23689459846581,23782935378259), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24646995573955,24748726926193)⟩,⟨powerIntervalFromScaled (399497766020490937/1000000000000000000:ℚ) (2627589027354,2632597814981), powerIntervalFromScaled (142796416084350219/250000000000000000:ℚ) (4422997611677,4428141862553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (430913774832390937/1000000000000000000:ℚ) (2933900248943,2939031122720), powerIntervalFromScaled (149267488968825219/250000000000000000:ℚ) (4717953199921,4723006023092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (784597993897490937/1000000000000000000:ℚ) (7023294651740,7026831734564), powerIntervalFromScaled (243735976118075219/250000000000000000:ℚ) (9637125067525,9637632647019)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24646995573955,24748726926193), powerIntervalFromScaled (313144168831/205579776000:ℚ) (25133503385312,25239495454715)⟩,⟨powerIntervalFromScaled (461982423894302219/1000000000000000000:ℚ) (3247030669002,3252239178646), powerIntervalFromScaled (555624588185961673/1000000000000000000:ℚ) (4248575190068,4253760435461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (487642536192602219/1000000000000000000:ℚ) (3513032859939,3518273302907), powerIntervalFromScaled (578508601446461673/1000000000000000000:ℚ) (4505837156784,4510958481537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368)⟩,⟨powerIntervalFromScaled (862112358157102219/1000000000000000000:ℚ) (8056399252934,8058880592444), powerIntervalFromScaled (967120778851261673/1000000000000000000:ℚ) (9524691182412,9525352119491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (313144168831/205579776000:ℚ) (25133503385312,25239495454715), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25625182867029,25735525019653)⟩,⟨powerIntervalFromScaled (47666241290861549/100000000000000000:ℚ) (3398405893665,3403636227972), powerIntervalFromScaled (571848341493749447/1000000000000000000:ℚ) (4430474191442,4435616463274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (49934627838741549/100000000000000000:ℚ) (3636518090148,3641763463365), powerIntervalFromScaled (591665206116649447/1000000000000000000:ℚ) (4655873357388,4660947662847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (88442445472751549/100000000000000000:ℚ) (8361898992098,8364030839585), powerIntervalFromScaled (991162593044249447/1000000000000000000:ℚ) (9871532621223,9871714496126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25625182867029,25735525019653), powerIntervalFromScaled (318709203949/205579776000:ℚ) (26122042719226,26236824937689)⟩,⟨powerIntervalFromScaled (491155368464978687/1000000000000000000:ℚ) (3549955893438,3555198449117), powerIntervalFromScaled (587888946081165943/1000000000000000000:ℚ) (4612651885783,4617740452437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (510797234127678687/1000000000000000000:ℚ) (3758622340952,3763866712278), powerIntervalFromScaled (604571616611065943/1000000000000000000:ℚ) (4804544365172,4809565284031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629)⟩,⟨powerIntervalFromScaled (906627858440078687/1000000000000000000:ℚ) (8669424608416,8671188600332), powerIntervalFromScaled (1015101505775165943/1000000000000000000:ℚ) (10220410110196,10220728068183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (26122042719226,26236824937689), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26624091580174,26743404460089)⟩,⟨powerIntervalFromScaled (505459869563658111/1000000000000000000:ℚ) (3701551495007,3706797049521), powerIntervalFromScaled (301872426203065417/500000000000000000:ℚ) (4794976896747,4800001450688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (521993818879158111/1000000000000000000:ℚ) (3879229141576,3884466973094), powerIntervalFromScaled (308613054944665417/500000000000000000:ℚ) (4951727651471,4956689261581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (928721275453658111/1000000000000000000:ℚ) (8978859818891,8980237999082), powerIntervalFromScaled (519468051739065417/500000000000000000:ℚ) (10571320004735,10572158134583)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26624091580174,26743404460089), powerIntervalFromScaled (324274239067/205579776000:ℚ) (27131338027269,27255272773724)⟩,⟨powerIntervalFromScaled (25978726013150491/50000000000000000:ℚ) (3853068045446,3858307755103), powerIntervalFromScaled (154853634597794103/250000000000000000:ℚ) (4977321911798,4982272567206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (26646723733785491/50000000000000000:ℚ) (3998225988721,4003452130083), powerIntervalFromScaled (157406747985494103/250000000000000000:ℚ) (5097304402798,5102201220546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (47535171805705491/50000000000000000:ℚ) (9290091221557,9291066040233), powerIntervalFromScaled (265666249784894103/250000000000000000:ℚ) (10924327955605,10925706165399)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (27131338027269,27255272773724), powerIntervalFromScaled (651330995693/411159552000:ℚ) (27386913009647,27513193080791)⟩,⟨powerIntervalFromScaled (13799689192018139/25000000000000000:ℚ) (4208126555335,4213319865229), powerIntervalFromScaled (608971916368334767/1000000000000000000:ℚ) (4855565888217,4860566964938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14052682202280639/25000000000000000:ℚ) (4320971635447,4326141080395), powerIntervalFromScaled (617524643063034767/1000000000000000000:ℚ) (4955216640292,4960176768136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887)⟩,⟨powerIntervalFromScaled (24776567824200639/25000000000000000:ℚ) (9870083665472,9870267578193), powerIntervalFromScaled (1056282218277934767/1000000000000000000:ℚ) (10829017251197,10830248012688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (651330995693/411159552000:ℚ) (27386913009647,27513193080791), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27643790577984,27772439002073)⟩,⟨powerIntervalFromScaled (139763861769533271/250000000000000000:ℚ) (4286842013934,4292019124717), powerIntervalFromScaled (308254686578963441/500000000000000000:ℚ) (4943354219206,4948319372403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (141882540263333271/250000000000000000:ℚ) (4381826046333,4386980871916), powerIntervalFromScaled (311692730747663441/500000000000000000:ℚ) (5023868390764,5028798643857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (250533316462933271/250000000000000000:ℚ) (10031044359692,10031088726941), powerIntervalFromScaled (533949848022713441/500000000000000000:ℚ) (11002689447948,11004189775814)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27643790577984,27772439002073), powerIntervalFromScaled (656896030811/411159552000:ℚ) (27901971787751,28033011668260)⟩,⟨powerIntervalFromScaled (283037644714265417/500000000000000000:ℚ) (4365473587957,4370632460967), powerIntervalFromScaled (623999239043875177/1000000000000000000:ℚ) (5031075095816,5036002135001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (286444188823215417/500000000000000000:ℚ) (4442216259324,4447355386773), powerIntervalFromScaled (629181756458875177/1000000000000000000:ℚ) (5092054836345,5096954094483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403)⟩,⟨powerIntervalFromScaled (506587754105365417/500000000000000000:ℚ) (10192216252541,10192493156823), powerIntervalFromScaled (1079489779358175177/1000000000000000000:ℚ) (11176810014250,11178584537561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (656896030811/411159552000:ℚ) (27901971787751,28033011668260), powerIntervalFromScaled (65967854837/41115955200:ℚ) (28161457690792,28294912206200)⟩,⟨powerIntervalFromScaled (286523463984925261/500000000000000000:ℚ) (4444007157216,4449145801196), powerIntervalFromScaled (631441334542626619/1000000000000000000:ℚ) (5118714004053,5123600789370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (289090875722375261/500000000000000000:ℚ) (4502129455809,4507251853358), powerIntervalFromScaled (634913327498626619/1000000000000000000:ℚ) (5159762531129,5164629725086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (512094644362975261/500000000000000000:ℚ) (10353770057671,10354283705126), powerIntervalFromScaled (1091052305310226619/1000000000000000000:ℚ) (11351365395894,11353418690841)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (28161457690792,28294912206200), powerIntervalFromScaled (662461065929/411159552000:ℚ) (28422249335346,28558141738929)⟩,⟨powerIntervalFromScaled (9062034333376081/15625000000000000:ℚ) (4522428818238,4527545289124), powerIntervalFromScaled (127767096333631943/200000000000000000:ℚ) (5206256637594,5211101079614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (4557891386764603/7812500000000000:ℚ) (4561553024645,4566657707063), powerIntervalFromScaled (128115995149771943/200000000000000000:ℚ) (5226978231449,5231812342514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640)⟩,⟨powerIntervalFromScaled (16174600897232331/15625000000000000:ℚ) (10515692721178,10516447267109), powerIntervalFromScaled (220517422487851943/200000000000000000:ℚ) (11526342180646,11528678770618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662461065929/411159552000:ℚ) (28422249335346,28558141738929), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (293422466767187231/500000000000000000:ℚ) (4600724878209,4605817278920), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (294286616173587231/500000000000000000:ℚ) (4620474558309,4625560586424), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (523065432824787231/500000000000000000:ℚ) (10677971330741,10678970879708), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1305900946457,1318040716240)⟩,⟨powerIntervalFromScaled (98825434384290771/250000000000000000:ℚ) (2587485424068,2592474579346), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (649651937/2141456000:ℚ) (724999122365,733698726102)⟩,⟨powerIntervalFromScaled (113433984137740771/250000000000000000:ℚ) (3162949802275,3168141873733), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1305900946457,1318040716240), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (257400828518429513/500000000000000000:ℚ) (3801619740370,3806862403679), powerIntervalFromScaled (751672114173596209/1000000000000000000:ℚ) (6598123196019,6602033585757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (724999122365,733698726102), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (293527394759229513/500000000000000000:ℚ) (4603121537414,4608213171227), powerIntervalFromScaled (809762296582796209/1000000000000000000:ℚ) (7353797808911,7357019266137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (243507777663029513/500000000000000000:ℚ) (3506455464510,3511695473260), powerIntervalFromScaled (735603983117296209/1000000000000000000:ℚ) (6393680856097,6397757010006)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (17606697611/34263296000:ℚ) (2311358376190,2326798635269)⟩,⟨powerIntervalFromScaled (161968815001291113/250000000000000000:ℚ) (5313912611651,5318702111044), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (649651937/1511616000:ℚ) (1560006351508,1573236356037)⟩,⟨powerIntervalFromScaled (180807871982091113/250000000000000000:ℚ) (6237641309736,6241837734257), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (17606697611/34263296000:ℚ) (2311358376190,2326798635269), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2550216814284,2566105347173)⟩,⟨powerIntervalFromScaled (656518292635718721/1000000000000000000:ℚ) (5417487225789,5422220932813), powerIntervalFromScaled (178400088370812687/250000000000000000:ℚ) (6117015164994,6121300762473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1560006351508,1573236356037), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (734826249411318721/1000000000000000000:ℚ) (6383836677004,6387920580159), powerIntervalFromScaled (197183888987862687/250000000000000000:ℚ) (7077308716195,7080795702939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (621631858354818721/1000000000000000000:ℚ) (5003296210946,5008235557349), powerIntervalFromScaled (170607191680812687/250000000000000000:ℚ) (5731712718854,5736260123654)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2550216814284,2566105347173), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2801942040718,2818192772738)⟩,⟨powerIntervalFromScaled (132279641024078619/200000000000000000:ℚ) (5476242257815,5480943058234), powerIntervalFromScaled (717238209404896449/1000000000000000000:ℚ) (6162491062658,6166743436236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679)⟩,⟨powerIntervalFromScaled (148500367765258619/200000000000000000:ℚ) (6481198329653,6485204645711), powerIntervalFromScaled (795355647304696449/1000000000000000000:ℚ) (7164000401443,7167405759874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (124526958949758619/200000000000000000:ℚ) (5015058796871,5019992958695), powerIntervalFromScaled (682399115268296449/1000000000000000000:ℚ) (5731349962225,5735897596511)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2801942040718,2818192772738), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2932664410699,2949062002916)⟩,⟨powerIntervalFromScaled (675947272126640109/1000000000000000000:ℚ) (5652589411001,5657186092782), powerIntervalFromScaled (704914746931877007/1000000000000000000:ℚ) (6008866788287,6013229456735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2109671736069,2124646269337)⟩,⟨powerIntervalFromScaled (758388845484540109/1000000000000000000:ℚ) (6684179008364,6688016909479), powerIntervalFromScaled (785859716462377007/1000000000000000000:ℚ) (7039752138302,7043274019839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2932664410699,2949062002916), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3066644664864,3083165265880)⟩,⟨powerIntervalFromScaled (168861458273229523/250000000000000000:ℚ) (5646482441440,5651082861281), powerIntervalFromScaled (88011165075602571/125000000000000000:ℚ) (5998620543683,6002990371066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2109671736069,2124646269337), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (189796178240354523/250000000000000000:ℚ) (6694398928056,6698228115295), powerIntervalFromScaled (98298573508477571/125000000000000000:ℚ) (7046654152941,7050169642985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3066644664864,3083165265880), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3203896061605,3220515063626)⟩,⟨powerIntervalFromScaled (674019609181978621/1000000000000000000:ℚ) (5629123939619,5633734933154), powerIntervalFromScaled (10974074288005857/15625000000000000:ℚ) (5976933225570,5981318123388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512)⟩,⟨powerIntervalFromScaled (759014657093378621/1000000000000000000:ℚ) (6692214789862,6696045841245), powerIntervalFromScaled (24561060490364839/31250000000000000:ℚ) (7040981586810,7044502330542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (45/128:ℚ) (1002779846492,1013317566859)⟩ ![
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3203896061605,3220515063626), powerIntervalFromScaled (82500280129/137053184000:ℚ) (3273752523638,3290411264497)⟩,⟨powerIntervalFromScaled (678743251320984417/1000000000000000000:ℚ) (5686679235364,5691254878534), powerIntervalFromScaled (173554478332610913/250000000000000000:ℚ) (5876509953006,5880963167384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512), powerIntervalFromScaled (53921110771/102789888000:ℚ) (2418680826437,2434335752297)⟩,⟨powerIntervalFromScaled (764350802540984417/1000000000000000000:ℚ) (6760856734907,6764628717445), powerIntervalFromScaled (194776022772585913/250000000000000000:ℚ) (6951774981887,6955377485918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (2627653547/4111595520:ℚ) (3734452865896,3751210239482)⟩,⟨powerIntervalFromScaled (632663353822484417/1000000000000000000:ℚ) (5133149917356,5138029866053), powerIntervalFromScaled (162309758381360913/250000000000000000:ℚ) (5330213843442,5334994751096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/128:ℚ) (1002779846492,1013317566859), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (82500280129/137053184000:ℚ) (3273752523638,3290411264497), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3344431647767,3361123696201)⟩,⟨powerIntervalFromScaled (677306821682777429/1000000000000000000:ℚ) (5669157619227,5673744112360), powerIntervalFromScaled (692687140621462577/1000000000000000000:ℚ) (5857644720629,5862110497362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/102789888000:ℚ) (2418680826437,2434335752297), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (763516408851977429/1000000000000000000:ℚ) (6750108966220,6753890263368), powerIntervalFromScaled (778194310341562577/1000000000000000000:ℚ) (6939953614689,6943566831493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2627653547/4111595520:ℚ) (3734452865896,3751210239482), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (630125990948977429/1000000000000000000:ℚ) (5103189884932,5108083957515), powerIntervalFromScaled (646617106395662577/1000000000000000000:ℚ) (5298887746476,5303685101818)⟩⟩]))

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (43/128:ℚ) (907337099985,917288785936)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3344431647767,3361123696201), powerIntervalFromScaled (252330236261/411159552000:ℚ) (3415935033017,3432653865860)⟩,⟨powerIntervalFromScaled (67564155688191873/100000000000000000:ℚ) (5648865893205,5653464855261), powerIntervalFromScaled (138185467559018307/200000000000000000:ℚ) (5835980434313,5840460530552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (649651937/1209292800:ℚ) (2548756786610,2564642899070)⟩,⟨powerIntervalFromScaled (76244265356091873/100000000000000000:ℚ) (6736285887136,6740079128306), powerIntervalFromScaled (155409015453678307/200000000000000000:ℚ) (6925029907939,6928656607976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (22330214183/34263296000:ℚ) (3898883434419,3915611665511)⟩,⟨powerIntervalFromScaled (62734577691681873/100000000000000000:ℚ) (5070425570874,5075334802514), powerIntervalFromScaled (128750398695638307/200000000000000000:ℚ) (5264722392827,5269537385858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (907337099985,917288785936), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (252330236261/411159552000:ℚ) (3415935033017,3432653865860), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3488264266098,3505003268849)⟩,⟨powerIntervalFromScaled (42109245875867701/62500000000000000:ℚ) (5625819294550,5630432292435), powerIntervalFromScaled (172234754563377863/250000000000000000:ℚ) (5811533262994,5816029380598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1209292800:ℚ) (2548756786610,2564642899070), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (47570622220123951/62500000000000000:ℚ) (6719398831647,6723206609499), powerIntervalFromScaled (193914210723552863/250000000000000000:ℚ) (6907016015539,6910658929727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22330214183/34263296000:ℚ) (3898883434419,3915611665511), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656)⟩,⟨powerIntervalFromScaled (39020197552073951/62500000000000000:ℚ) (5034879747772,5039805084299), powerIntervalFromScaled (160161044528327863/250000000000000000:ℚ) (5227741337436,5232575065811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (41/128:ℚ) (817076183279,826431405674)⟩ ![
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3488264266098,3505003268849), powerIntervalFromScaled (51431926427/82231910400:ℚ) (3561420921618,3578173388995)⟩,⟨powerIntervalFromScaled (335813221487356591/500000000000000000:ℚ) (5600034504721,5604663046664), powerIntervalFromScaled (686722709278010449/1000000000000000000:ℚ) (5784320819589,5788834598515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (18839906173/34263296000:ℚ) (2682557961035,2698650346685)⟩,⟨powerIntervalFromScaled (379789373602856591/500000000000000000:ℚ) (6699460624829,6703285488054), powerIntervalFromScaled (774030072997210449/1000000000000000000:ℚ) (6885925584894,6889587397392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656), powerIntervalFromScaled (68289946423/102789888000:ℚ) (4067186001434,4083851770342)⟩,⟨powerIntervalFromScaled (310529302420006591/500000000000000000:ℚ) (4996576899312,5001519189706), powerIntervalFromScaled (637294157771110449/1000000000000000000:ℚ) (5187969841478,5192823303007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (817076183279,826431405674), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (51431926427/82231910400:ℚ) (3561420921618,3578173388995), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3635406562292,3652165698775)⟩,⟨powerIntervalFromScaled (334638793468024347/500000000000000000:ℚ) (5571529654871,5576175183833), powerIntervalFromScaled (68427895255483903/100000000000000000:ℚ) (5754362166617,5758895178340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/34263296000:ℚ) (2682557961035,2698650346685), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (378894737576424347/500000000000000000:ℚ) (6676485586207,6680330032339), powerIntervalFromScaled (77216524861313903/100000000000000000:ℚ) (6861773760505,6865457101538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68289946423/102789888000:ℚ) (4067186001434,4083851770342), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (308776292292524347/500000000000000000:ℚ) (4955543235243,4960503224157), powerIntervalFromScaled (63370244457323903/100000000000000000:ℚ) (5145434887027,5150308972211)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3635406562292,3652165698775), powerIntervalFromScaled (87329676003/137053184000:ℚ) (3710222739136,3726981659510)⟩,⟨powerIntervalFromScaled (166675470713794511/250000000000000000:ℚ) (5540324332579,5544988219702), powerIntervalFromScaled (681608304740145037/1000000000000000000:ℚ) (5721677823037,5726231564015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2820101718687,2836374483426)⟩,⟨powerIntervalFromScaled (188940650115894511/250000000000000000:ℚ) (6650489534303,6654356002568), powerIntervalFromScaled (770062866577645037/1000000000000000000:ℚ) (6834577188746,6838284627460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (69589250297/102789888000:ℚ) (4239375472206,4255944590786)⟩,⟨powerIntervalFromScaled (153451397431894511/250000000000000000:ℚ) (4911806708189,4916785028506), powerIntervalFromScaled (629869565853545037/1000000000000000000:ℚ) (5100165193514,5105060678112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (87329676003/137053184000:ℚ) (3710222739136,3726981659510), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3785870991667,3802622721549)⟩,⟨powerIntervalFromScaled (2655599448081931/4000000000000000:ℚ) (5506439589850,5511123127939), powerIntervalFromScaled (678711338066779907/1000000000000000000:ℚ) (5686289772363,5690865657538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2820101718687,2836374483426), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (3013994397291931/4000000000000000:ℚ) (6621489792357,6625380656545), powerIntervalFromScaled (767723440111679907/1000000000000000000:ℚ) (6804354023837,6808088061193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69589250297/102789888000:ℚ) (4239375472206,4255944590786), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4326932392611,4343440096957)⟩,⟨powerIntervalFromScaled (2439272497918731/4000000000000000:ℚ) (4865397032358,4870394197778), powerIntervalFromScaled (625796064759779907/1000000000000000000:ℚ) (5052191236030,5057108773664)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3785870991667,3802622721549), powerIntervalFromScaled (263954041/403097600:ℚ) (3939669825496,3956385897176)⟩,⟨powerIntervalFromScaled (326571256683604619/500000000000000000:ℚ) (5376958676871,5381714554201), powerIntervalFromScaled (169972251141565939/250000000000000000:ℚ) (5700667317230,5705234243321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4326932392611,4343440096957), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (298323659435104619/500000000000000000:ℚ) (4713089438120,4718143986570), powerIntervalFromScaled (156445716117965939/250000000000000000:ℚ) (5052036006325,5056953614266)⟩⟩])

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3939669825496,3956385897176), powerIntervalFromScaled (137031258847/205579776000:ℚ) (4096815157013,4113466615864)⟩,⟨powerIntervalFromScaled (40390366483461801/62500000000000000:ℚ) (5294456916993,5299256577476), powerIntervalFromScaled (16817191776895857/25000000000000000:ℚ) (5612928123483,5617548913744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254)⟩,⟨powerIntervalFromScaled (46117969131024301/62500000000000000:ℚ) (6422612050067,6426665304829), powerIntervalFromScaled (19082686547233357/25000000000000000:ℚ) (6747418373875,6751201999028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (12139584997/17131648000:ℚ) (4686950157071,4703122471281)⟩,⟨powerIntervalFromScaled (36705017387105551/62500000000000000:ℚ) (4605697165726,4610787973393), powerIntervalFromScaled (15403917151045857/25000000000000000:ℚ) (4939235506706,4944202395262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (137031258847/205579776000:ℚ) (4096815157013,4113466615864), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (997582076880453/1562500000000000:ℚ) (5201711275022,5206557967486), powerIntervalFromScaled (664594158833615623/1000000000000000000:ℚ) (5514829623496,5519508323496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (4569058659419937/6250000000000000:ℚ) (6336098634994,6340219809939), powerIntervalFromScaled (756231066962515623/1000000000000000000:ℚ) (6656495111794,6660356505362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/17131648000:ℚ) (4686950157071,4703122471281), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (1802998154725281/3125000000000000:ℚ) (4488272012092,4493398380657), powerIntervalFromScaled (605580658827815623/1000000000000000000:ℚ) (4816229285821,4821245728282)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (72137676329/102789888000:ℚ) (4588448517409,4604725498470)⟩,⟨powerIntervalFromScaled (306528744245373787/500000000000000000:ℚ) (4903089117416,4908071025417), powerIntervalFromScaled (165535118484885907/250000000000000000:ℚ) (5485196702678,5489892408955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (353715134534823787/500000000000000000:ℚ) (6040126441474,6044467115604), powerIntervalFromScaled (188687561239285907/250000000000000000:ℚ) (6637517294616,6641394698031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5256541283670,5271929873592)⟩,⟨powerIntervalFromScaled (273168525489273787/500000000000000000:ℚ) (4145526295140,4150730992143), powerIntervalFromScaled (150146641527235907/250000000000000000:ℚ) (4758483721824,4763521890923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/102789888000:ℚ) (4588448517409,4604725498470), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4933150776915,4949020794288)⟩,⟨powerIntervalFromScaled (74045063060167291/125000000000000000:ℚ) (4663845212286,4668916824796), powerIntervalFromScaled (640479512111473797/1000000000000000000:ℚ) (5225784195925,5230618905469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (86040910322417291/125000000000000000:ℚ) (5804018206388,5808519219559), powerIntervalFromScaled (734900541837073797/1000000000000000000:ℚ) (6384776829357,6388859993366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5256541283670,5271929873592), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335)⟩,⟨powerIntervalFromScaled (65022718297079791/125000000000000000:ℚ) (3859629070299,3864868332641), powerIntervalFromScaled (573670235485373797/1000000000000000000:ℚ) (4451049891589,4456186624350)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4933150776915,4949020794288), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5663629688237,5678284467315)⟩,⟨powerIntervalFromScaled (66377135810211419/125000000000000000:ℚ) (3977290021734,3982518589954), powerIntervalFromScaled (77843744316020371/125000000000000000:ℚ) (5016409961827,5021343525583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247)⟩,⟨powerIntervalFromScaled (55902808348561419/125000000000000000:ℚ) (3097029582757,3102206542798), powerIntervalFromScaled (68806393225895371/125000000000000000:ℚ) (4191075929278,4196272473016)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5663629688237,5678284467315), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (280663515588262769/500000000000000000:ℚ) (4312237725652,4317409169003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (238670019929512769/500000000000000000:ℚ) (3405445404449,3410676516481)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (796751069/755808000:ℚ) (11224718622992,11230641776490)⟩,⟨powerIntervalFromScaled (4625822351/1000000000000:ℚ) (3972511682,4017086657), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11224718622992,11230641776490), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430088415672615623/1000000000000000000:ℚ) (2925718342931,2930846570568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (685381799450215623/1000000000000000000:ℚ) (5767876216973,5772400580401)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17438864315074,17483203852847)⟩,⟨powerIntervalFromScaled (160154728576594803/1000000000000000000:ℚ) (693930401337,696573473691), powerIntervalFromScaled (375202594103996209/1000000000000000000:ℚ) (2398096576442,2402980804789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838)⟩,⟨powerIntervalFromScaled (80119955747494803/1000000000000000000:ℚ) (253026307807,254355433428), powerIntervalFromScaled (301334388303096209/1000000000000000000:ℚ) (1742494390028,1746838073332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (653290506407296209/1000000000000000000:ℚ) (5378733434579,5383488350148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17438864315074,17483203852847), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18861065250536,18915791169749)⟩,⟨powerIntervalFromScaled (106662270158529513/500000000000000000:ℚ) (1053578168657,1056961996404), powerIntervalFromScaled (111466390458735317/250000000000000000:ℚ) (3083351770857,3088525346303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (69985720742029513/500000000000000000:ℚ) (570299648876,572631905493), powerIntervalFromScaled (94909053819635317/250000000000000000:ℚ) (2439484494813,2444393417995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (244675734374929513/500000000000000000:ℚ) (3530980165074,3536221703688), powerIntervalFromScaled (186953352694360317/250000000000000000:ℚ) (6548843256387,6552794438580)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18861065250536,18915791169749), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19594933757510,19655214586015)⟩,⟨powerIntervalFromScaled (155056820808611281/500000000000000000:ℚ) (1816931775380,1821352448868), powerIntervalFromScaled (218424318547847427/500000000000000000:ℚ) (2992943774315,2998092784916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098)⟩,⟨powerIntervalFromScaled (122185391755861281/500000000000000000:ℚ) (1284161748421,1287922895302), powerIntervalFromScaled (187397748251997427/500000000000000000:ℚ) (2394307456702,2399189373579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (304858026288061281/500000000000000000:ℚ) (4864210842674,4869208481519), powerIntervalFromScaled (375564242549997427/500000000000000000:ℚ) (6591173440960,6595089615326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19594933757510,19655214586015), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20344048409938,20410129978921)⟩,⟨powerIntervalFromScaled (335420320579382697/1000000000000000000:ℚ) (2036870935031,2041494311314), powerIntervalFromScaled (46690445523088327/100000000000000000:ℚ) (3297543879696,3302760767590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (273834220171482697/1000000000000000000:ℚ) (1515768218915,1519848570544), powerIntervalFromScaled (40926726295608327/100000000000000000:ℚ) (2721706289439,2726757747413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (647204418802182697/1000000000000000000:ℚ) (5305899769102,5310693465656), powerIntervalFromScaled (79378562822748327/100000000000000000:ℚ) (7143410707662,7146835589115)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20344048409938,20410129978921), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20724338601216,20793413811280)⟩,⟨powerIntervalFromScaled (77058174323161309/200000000000000000:ℚ) (2492591724744,2497530871075), powerIntervalFromScaled (457124760607169573/1000000000000000000:ℚ) (3197418401675,3202617592422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20175261670088,20240024997684)⟩,⟨powerIntervalFromScaled (65619544749321309/200000000000000000:ℚ) (1972423282437,1976990943444), powerIntervalFromScaled (401785879247569573/1000000000000000000:ℚ) (2649539006315,2654558168993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (141904100610581309/200000000000000000:ℚ) (6066139809065,6070462004507), powerIntervalFromScaled (790407894345469573/1000000000000000000:ℚ) (7099177143549,7102643680973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20724338601216,20793413811280), powerIntervalFromScaled (144578614439/102789888000:ℚ) (21108458915787,21180590520858)⟩,⟨powerIntervalFromScaled (1988039637254519/5000000000000000:ℚ) (2609502938801,2614502981380), powerIntervalFromScaled (470778414726304853/1000000000000000000:ℚ) (3337472554146,3342695283504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20175261670088,20240024997684), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1713501171690519/5000000000000000:ℚ) (2101583006943,2106259400751), powerIntervalFromScaled (417798296531704853/1000000000000000000:ℚ) (2804736605764,2809821849734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3640797739511019/5000000000000000:ℚ) (6299648192453,6303797481734), powerIntervalFromScaled (810531200214704853/1000000000000000000:ℚ) (7363971223381,7367182624710)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (21108458915787,21180590520858), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21496415461171,21571666642234)⟩,⟨powerIntervalFromScaled (51204267273808523/125000000000000000:ℚ) (2725260867648,2730313845229), powerIntervalFromScaled (484144622247665429/1000000000000000000:ℚ) (3476387114028,3481624913364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940)⟩,⟨powerIntervalFromScaled (44633928980246023/125000000000000000:ℚ) (2231175291586,2235949399146), powerIntervalFromScaled (433583888218265429/1000000000000000000:ℚ) (2960418477870,2965557704941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (93321755468958523/125000000000000000:ℚ) (6533039750532,6537003902779), powerIntervalFromScaled (830434868588165429/1000000000000000000:ℚ) (7628845284236,7631787909579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21496415461171,21571666642234), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21888214303716,21966648666473)⟩,⟨powerIntervalFromScaled (105341838819565771/250000000000000000:ℚ) (2839704588636,2844803006843), powerIntervalFromScaled (497221047882026843/1000000000000000000:ℚ) (3613995724185,3619240649761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (92802331378840771/250000000000000000:ℚ) (2361009952344,2365871187609), powerIntervalFromScaled (449140486161526843/1000000000000000000:ℚ) (3116395853832,3121577458926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (191190487983465771/250000000000000000:ℚ) (6766154693454,6769922075535), powerIntervalFromScaled (850116681454626843/1000000000000000000:ℚ) (7893633485346,7896294335049)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21888214303716,21966648666473), powerIntervalFromScaled (590387947441/411159552000:ℚ) (22085556471049,22165606408885)⟩,⟨powerIntervalFromScaled (446761440192481173/1000000000000000000:ℚ) (3092380234869,3097556054100), powerIntervalFromScaled (61251467528984049/125000000000000000:ℚ) (3537922047009,3543163974511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21621168921162,21697430126773)⟩,⟨powerIntervalFromScaled (399067933128781173/1000000000000000000:ℚ) (2623472011103,2628478823701), powerIntervalFromScaled (55399264002584049/125000000000000000:ℚ) (3056478681967,3061645355404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (796677243046781173/1000000000000000000:ℚ) (7181346591840,7184735437329), powerIntervalFromScaled (105779447030309049/125000000000000000:ℚ) (7841195364925,7843913034549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (22085556471049,22165606408885), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22283861469207,22365543041775)⟩,⟨powerIntervalFromScaled (452539689932343383/1000000000000000000:ℚ) (3150810470073,3155999907048), powerIntervalFromScaled (19847828808445781/40000000000000000:ℚ) (3603145398245,3608390036857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21621168921162,21697430126773), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779)⟩,⟨powerIntervalFromScaled (406100934943643383/1000000000000000000:ℚ) (2691088921716,2696127015646), powerIntervalFromScaled (18026251380461781/40000000000000000:ℚ) (3131727638529,3136912799291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (805741072942843383/1000000000000000000:ℚ) (7300664628431,7303938278880), powerIntervalFromScaled (34230591354817781/40000000000000000:ℚ) (7970141165314,7972718225700)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22283861469207,22365543041775), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22483130045175,22566459364573)⟩,⟨powerIntervalFromScaled (458243723161825761/1000000000000000000:ℚ) (3208825347590,3214026777468), powerIntervalFromScaled (502305765390214823/1000000000000000000:ℚ) (3667954545627,3673200211591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779), powerIntervalFromScaled (147470989699/102789888000:ℚ) (22044288311919,22123999727269)⟩,⟨powerIntervalFromScaled (413074739711925761/1000000000000000000:ℚ) (2758666803242,2763733740344), powerIntervalFromScaled (458059801659814823/1000000000000000000:ℚ) (3206949537677,3212150603318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (814747355682225761/1000000000000000000:ℚ) (7419833741875,7422989570163), powerIntervalFromScaled (865237096344814823/1000000000000000000:ℚ) (8098968533848,8101402148772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22483130045175,22566459364573), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22683362943476,22768356174109)⟩,⟨powerIntervalFromScaled (57984160671512153/125000000000000000:ℚ) (3266407045321,3271618900240), powerIntervalFromScaled (254170801229475439/500000000000000000:ℚ) (3732331008804,3737576079733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (22044288311919,22123999727269), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (52498639005812153/125000000000000000:ℚ) (2826185105800,2831278503718), powerIntervalFromScaled (232702205257675439/500000000000000000:ℚ) (3282123520867,3287337968823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (102961981273137153/125000000000000000:ℚ) (7538835469580,7541870922311), powerIntervalFromScaled (437326127371325439/500000000000000000:ℚ) (8227658380235,8229945790702)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22683362943476,22768356174109), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22884560906192,22971234264632)⟩,⟨powerIntervalFromScaled (46942812449078843/100000000000000000:ℚ) (3323538091660,3328758860194), powerIntervalFromScaled (514302960719204101/1000000000000000000:ℚ) (3796256646628,3801499560964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22471867293399,22555103263904)⟩,⟨powerIntervalFromScaled (42684381890758843/100000000000000000:ℚ) (2893623712677,2898741244728), powerIntervalFromScaled (472689860646404101/1000000000000000000:ℚ) (3357229137705,3362454505133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (83258631776208843/100000000000000000:ℚ) (7657651590716,7660564187862), powerIntervalFromScaled (884010002704304101/1000000000000000000:ℚ) (8356191851973,8358330375884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22884560906192,22971234264632), powerIntervalFromScaled (100410239521/68526592000:ℚ) (23086724672980,23175094427826)⟩,⟨powerIntervalFromScaled (59363498854506523/125000000000000000:ℚ) (3380201356380,3385429582992), powerIntervalFromScaled (20807582881367907/40000000000000000:ℚ) (3859713648679,3864952905151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22471867293399,22555103263904), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383)⟩,⟨powerIntervalFromScaled (54204828694594023/125000000000000000:ℚ) (2960962923441,2966102318455), powerIntervalFromScaled (19196636163595907/40000000000000000:ℚ) (3432246330881,3437480214477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (105177315258644023/125000000000000000:ℚ) (7776264120650,7779051455194), powerIntervalFromScaled (35732403455363907/40000000000000000:ℚ) (8484550329012,8486537360826)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (23086724672980,23175094427826), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23289854981089,23379937452833)⟩,⟨powerIntervalFromScaled (480312637070236613/1000000000000000000:ℚ) (3436380042046,3441614326516), powerIntervalFromScaled (526001170780531581/1000000000000000000:ℚ) (3922684527285,3927918684339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066)⟩,⟨powerIntervalFromScaled (440373315511836613/1000000000000000000:ℚ) (3028183438174,3033342480318), powerIntervalFromScaled (487082295303831581/1000000000000000000:ℚ) (3507155422069,3512395477863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (850192229060936613/1000000000000000000:ℚ) (7894655305601,7897315043164), powerIntervalFromScaled (902552254401531581/1000000000000000000:ℚ) (8612715418628,8614548429011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23289854981089,23379937452833), powerIntervalFromScaled (607290833/411159552:ℚ) (23493952565380,23585764126266)⟩,⟨powerIntervalFromScaled (485641818157041411/1000000000000000000:ℚ) (3492057675921,3497296672766), powerIntervalFromScaled (106347498760040509/200000000000000000:ℚ) (3985152109966,3990379785193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (447047650505441411/1000000000000000000:ℚ) (3095266342763,3100442871330), powerIntervalFromScaled (98837758224180509/200000000000000000:ℚ) (3581937098706,3587181041839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (858907206948741411/1000000000000000000:ℚ) (8012807617570,8015337496041), powerIntervalFromScaled (182347251558920509/200000000000000000:ℚ) (8740668950535,8742345486012)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23493952565380,23585764126266), powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23596364315088,23689046576273)⟩,⟨powerIntervalFromScaled (498495008065273261/1000000000000000000:ℚ) (3627491392911,3632736610656), powerIntervalFromScaled (263522707379820529/500000000000000000:ℚ) (3934033118428,3939266202617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (20139210047/13705318400:ℚ) (23230883746601,23320468151926)⟩,⟨powerIntervalFromScaled (461261127188573261/1000000000000000000:ℚ) (3239648795935,3244855987826), powerIntervalFromScaled (245093786162470529/500000000000000000:ℚ) (3539771409581,3545013437410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952)⟩,⟨powerIntervalFromScaled (875162942904373261/1000000000000000000:ℚ) (8234656817493,8236936194497), powerIntervalFromScaled (454387220013770529/500000000000000000:ℚ) (8699339661717,8701067032308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23596364315088,23689046576273), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23699018158340,23792575232231)⟩,⟨powerIntervalFromScaled (125284116572217983/250000000000000000:ℚ) (3655523805407,3660769401686), powerIntervalFromScaled (264911385337708943/500000000000000000:ℚ) (3964266712379,3969496711075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/13705318400:ℚ) (23230883746601,23320468151926), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710)⟩,⟨powerIntervalFromScaled (116147102360042983/250000000000000000:ℚ) (3273744605811,3278957684723), powerIntervalFromScaled (246829820511658943/500000000000000000:ℚ) (3576351826925,3581595557178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (219877989808267983/250000000000000000:ℚ) (8294330962222,8296541496538), powerIntervalFromScaled (456643170147308943/500000000000000000:ℚ) (8762323308842,8763973098295)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23699018158340,23792575232231), powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23801914186329,23896350191766)⟩,⟨powerIntervalFromScaled (20150357859616437/40000000000000000:ℚ) (3683421638778,3688667307659), powerIntervalFromScaled (106516227205072233/200000000000000000:ℚ) (3994365293800,3999591894456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710), powerIntervalFromScaled (303387454579/205579776000:ℚ) (23450263827043,23541704573186)⟩,⟨powerIntervalFromScaled (18716020154156437/40000000000000000:ℚ) (3307795701892,3313014155013), powerIntervalFromScaled (99423314833472233/200000000000000000:ℚ) (3612889684016,3618134582467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862)⟩,⟨powerIntervalFromScaled (35353847591296437/40000000000000000:ℚ) (8353936431214,8356077592071), powerIntervalFromScaled (183556706966992233/200000000000000000:ℚ) (8825243219751,8826814863249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23801914186329,23896350191766), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23905052490102,24000371552345)⟩,⟨powerIntervalFromScaled (506362418790174201/1000000000000000000:ℚ) (3711182941965,3716428384219), powerIntervalFromScaled (535320478892987231/1000000000000000000:ℚ) (4024326837784,4029549734936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (303387454579/205579776000:ℚ) (23450263827043,23541704573186), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (471197382861574201/1000000000000000000:ℚ) (3341799853517,3347023174914), powerIntervalFromScaled (500558342308787231/1000000000000000000:ℚ) (3649382697385,3654628237022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (888165606310774201/1000000000000000000:ℚ) (8413471108070,8415542373648), powerIntervalFromScaled (922265993490787231/1000000000000000000:ℚ) (8888097209937,8889590151946)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23905052490102,24000371552345), powerIntervalFromScaled (81777010379/54821273600:ℚ) (24008433160561,24104639411286)⟩,⟨powerIntervalFromScaled (50894685344281357/100000000000000000:ℚ) (3738805782396,3744050705453), powerIntervalFromScaled (134510191876422793/250000000000000000:ℚ) (4054149337710,4059368232939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (304686758453/205579776000:ℚ) (23670764802500,23764080897603)⟩,⟨powerIntervalFromScaled (47447901902411357/100000000000000000:ℚ) (3375754850909,3380982541509), powerIntervalFromScaled (125996229034347793/250000000000000000:ℚ) (3685828603969,3691074264973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677)⟩,⟨powerIntervalFromScaled (89247018070801357/100000000000000000:ℚ) (8472932889370,8474933746776), powerIntervalFromScaled (231683421561197793/250000000000000000:ℚ) (8950883107811,8952296802059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (81777010379/54821273600:ℚ) (24008433160561,24104639411286), powerIntervalFromScaled (614534926811/411159552000:ℚ) (24112056288460,24209153865751)⟩,⟨powerIntervalFromScaled (102302444167399523/200000000000000000:ℚ) (3766288245796,3771532363713), powerIntervalFromScaled (108148394046425951/200000000000000000:ℚ) (4083830805040,4089045406932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304686758453/205579776000:ℚ) (23670764802500,23764080897603), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218)⟩,⟨powerIntervalFromScaled (95549077006179523/200000000000000000:ℚ) (3409658504840,3414890072412), powerIntervalFromScaled (101479253295765951/200000000000000000:ℚ) (3722225160786,3727470430517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (179351976999079523/200000000000000000:ℚ) (8532319684557,8534249629798), powerIntervalFromScaled (186237316643705951/200000000000000000:ℚ) (9013598754565,9014932664018)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (24112056288460,24209153865751), powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24215921964413,24313915012748)⟩,⟨powerIntervalFromScaled (514058491493194619/1000000000000000000:ℚ) (3793628435994,3798871469408), powerIntervalFromScaled (67928006947661717/125000000000000000:ℚ) (4113369269140,4118579293248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218), powerIntervalFromScaled (101995354109/68526592000:ℚ) (23892387583473,23987598099873)⟩,⟨powerIntervalFromScaled (480996453698594619/1000000000000000000:ℚ) (3443508646306,3448743605444), powerIntervalFromScaled (63849045536724217/125000000000000000:ℚ) (3758570144627,3763814517603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643)⟩,⟨powerIntervalFromScaled (901034691323494619/1000000000000000000:ℚ) (8591629415799,8593487953761), powerIntervalFromScaled (116953081833849217/125000000000000000:ℚ) (9076242004047,9077495600883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24215921964413,24313915012748), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24320030278885,24418922949136)⟩,⟨powerIntervalFromScaled (516585636063795951/1000000000000000000:ℚ) (3820824474752,3826066150844), powerIntervalFromScaled (54608699220188017/100000000000000000:ℚ) (4142762777115,4147967945918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101995354109/68526592000:ℚ) (23892387583473,23987598099873), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (484232197969795951/1000000000000000000:ℚ) (3477303126210,3482540998311), powerIntervalFromScaled (51417318067698017/100000000000000000:ℚ) (3794861351757,3800104329634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (905294571971695951/1000000000000000000:ℚ) (8650860017872,8652646662295), powerIntervalFromScaled (94004787099728017/100000000000000000:ℚ) (9138810722651,9139983488238)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24320030278885,24418922949136), powerIntervalFromScaled (72724349849/48371712000:ℚ) (24424381322203,24524177771619)⟩,⟨powerIntervalFromScaled (259546812665205881/500000000000000000:ℚ) (3847874501571,3853114554026), powerIntervalFromScaled (137182687220000219/250000000000000000:ℚ) (4172009393621,4177209436484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (307285366201/205579776000:ℚ) (24115133077324,24212257151373)⟩,⟨powerIntervalFromScaled (243726295455955881/500000000000000000:ℚ) (3511039815052,3516280128300), powerIntervalFromScaled (129384671713850219/250000000000000000:ℚ) (3831096597620,3836337689173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103)⟩,⟨powerIntervalFromScaled (454769749673105881/500000000000000000:ℚ) (8710009438031,8711723711480), powerIntervalFromScaled (236114050682100219/250000000000000000:ℚ) (9201302789182,9202394214055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (72724349849/48371712000:ℚ) (24424381322203,24524177771619), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24528975184545,24629679576751)⟩,⟨powerIntervalFromScaled (521582430204519909/1000000000000000000:ℚ) (3874776673538,3880014842502), powerIntervalFromScaled (110271058907756057/200000000000000000:ℚ) (4201107200708,4206301853844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (307285366201/205579776000:ℚ) (24115133077324,24212257151373), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238)⟩,⟨powerIntervalFromScaled (490657605716619909/1000000000000000000:ℚ) (3544716602641,3549958891982), powerIntervalFromScaled (104177770837496057/200000000000000000:ℚ) (3867273716555,3872512437660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (913769445980219909/1000000000000000000:ℚ) (8769075635906,8770717069748), powerIntervalFromScaled (189769924105716057/200000000000000000:ℚ) (9263716094750,9264725678585)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24528975184545,24629679576751), powerIntervalFromScaled (413714447769/274106368000:ℚ) (24633811955951,24735428460936)⟩,⟨powerIntervalFromScaled (32753251357763959/62500000000000000:ℚ) (3901529165135,3906765197176), powerIntervalFromScaled (110792119647332781/200000000000000000:ℚ) (4230054297655,4235243304083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238), powerIntervalFromScaled (12343386803/8223191040:ℚ) (24339002188298,24438059020186)⟩,⟨powerIntervalFromScaled (30865450981082709/62500000000000000:ℚ) (3578331397788,3583575204912), powerIntervalFromScaled (104844730832332781/200000000000000000:ℚ) (3903390561520,3908626435132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517)⟩,⟨powerIntervalFromScaled (57374024033201459/62500000000000000:ℚ) (8828056583364,8829624717745), powerIntervalFromScaled (190645619038952781/200000000000000000:ℚ) (9326048542650,9326975794241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (413714447769/274106368000:ℚ) (24633811955951,24735428460936), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24738891726317,24841424520427)⟩,⟨powerIntervalFromScaled (16453199095472643/31250000000000000:ℚ) (3928130168097,3933363816164), powerIntervalFromScaled (556546629166641707/1000000000000000000:ℚ) (4258848800811,4264031910314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8223191040:ℚ) (24339002188298,24438059020186), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (7765959285778509/15625000000000000:ℚ) (3611882128042,3617127001364), powerIntervalFromScaled (527543058395541707/1000000000000000000:ℚ) (3939445003827,3944677559957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28818258993160143/31250000000000000:ℚ) (8886950264414,8888444648230), powerIntervalFromScaled (957591597655641707/1000000000000000000:ℚ) (9388298048256,9389142485488)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24738891726317,24841424520427), powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24844214585397,24947667851327)⟩,⟨powerIntervalFromScaled (528933449487921367/1000000000000000000:ℚ) (3954577891240,3959808914620), powerIntervalFromScaled (559113356654543821/1000000000000000000:ℚ) (4287488843439,4292665812527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (103294657983/68526592000:ℚ) (24563995817552,24665004671125)⟩,⟨powerIntervalFromScaled (500180115050021367/1000000000000000000:ℚ) (3645366739408,3650612234041), powerIntervalFromScaled (530847038634343821/1000000000000000000:ℚ) (3975434932877,3980663708575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483)⟩,⟨powerIntervalFromScaled (926369128634721367/1000000000000000000:ℚ) (8945754675084,8947174865957), powerIntervalFromScaled (961940098970143821/1000000000000000000:ℚ) (9450462538904,9451223688733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24844214585397,24947667851327), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24949780622805,25054158549590)⟩,⟨powerIntervalFromScaled (531345228437591811/1000000000000000000:ℚ) (3980870560307,3986098724585), powerIntervalFromScaled (561660750158576691/1000000000000000000:ℚ) (4315972575572,4321143167435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103294657983/68526592000:ℚ) (24563995817552,24665004671125), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508)⟩,⟨powerIntervalFromScaled (503323351653091811/1000000000000000000:ℚ) (3678783196080,3684028873819), powerIntervalFromScaled (534135566750376691/1000000000000000000:ℚ) (4011358255914,4016582795242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (930538880118191811/1000000000000000000:ℚ) (9004467823311,9005813387563), powerIntervalFromScaled (966273570326476691/1000000000000000000:ℚ) (9512539953791,9513217352215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24949780622805,25054158549590), powerIntervalFromScaled (250160427011/164463820800:ℚ) (25055589928015,25160896711021)⟩,⟨powerIntervalFromScaled (266868839721346091/500000000000000000:ℚ) (4007006417822,4012231494836), powerIntervalFromScaled (35261798704198779/62500000000000000:ℚ) (4344298163855,4349462148326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508), powerIntervalFromScaled (311183277823/205579776000:ℚ) (24790114863172,24893095065760)⟩,⟨powerIntervalFromScaled (253225538946346091/500000000000000000:ℚ) (3712129480189,3717374909486), powerIntervalFromScaled (33588038421317529/62500000000000000:ℚ) (4047212897767,4052432751785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755)⟩,⟨powerIntervalFromScaled (467346757689296091/500000000000000000:ℚ) (9063087728840,9064358241468), powerIntervalFromScaled (60661998940036279/62500000000000000:ℚ) (9574528243863,9575121435900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (250160427011/164463820800:ℚ) (25055589928015,25160896711021), powerIntervalFromScaled (39163026031/25697472000:ℚ) (25161642590358,25267882431279)⟩,⟨powerIntervalFromScaled (536110774163890937/1000000000000000000:ℚ) (4032983722939,4038205490742), powerIntervalFromScaled (56669741369932899/100000000000000000:ℚ) (4372463791419,4377620944930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (24790114863172,24893095065760), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (509563267679590937/1000000000000000000:ℚ) (3745403591547,3750648347489), powerIntervalFromScaled (54066615472862899/100000000000000000:ℚ) (4082996800623,4088211527358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (938833007682790937/1000000000000000000:ℚ) (9121612423116,9122807467764), powerIntervalFromScaled (97489530855592899/100000000000000000:ℚ) (9636425371722,9636933911382)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (25161642590358,25267882431279), powerIntervalFromScaled (418543843643/274106368000:ℚ) (25267938699030,25375115805873)⟩,⟨powerIntervalFromScaled (538464484382879333/1000000000000000000:ℚ) (4058800751298,4064018994113), powerIntervalFromScaled (569186623301761673/1000000000000000000:ℚ) (4400467657723,4405617763264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (312482581697/205579776000:ℚ) (25017360220199,25122331162439)⟩,⟨powerIntervalFromScaled (512659895040879333/1000000000000000000:ℚ) (3778603547408,3783847211693), powerIntervalFromScaled (543908158958361673/1000000000000000000:ℚ) (4118707923784,4123917088214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268)⟩,⟨powerIntervalFromScaled (942957330415879333/1000000000000000000:ℚ) (9180039949173,9181159118109), powerIntervalFromScaled (979183518441261673/1000000000000000000:ℚ) (9698229311511,9698652761775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (418543843643/274106368000:ℚ) (25267938699030,25375115805873), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25374478343083,25482596930164)⟩,⟨powerIntervalFromScaled (67599847750241371/125000000000000000:ℚ) (4084455794892,4089670303069), powerIntervalFromScaled (142914094512211291/250000000000000000:ℚ) (4428307978431,4433450825507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (25017360220199,25122331162439), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654)⟩,⟨powerIntervalFromScaled (64467616764853871/125000000000000000:ℚ) (3811727382227,3816969543141), powerIntervalFromScaled (136783649949461291/250000000000000000:ℚ) (4154344243446,4159547417474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (118383307135103871/125000000000000000:ℚ) (9238368361548,9239411255635), powerIntervalFromScaled (245864146097511291/250000000000000000:ℚ) (9759938048820,9760275981611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25374478343083,25482596930164), powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25481261611434,25590325899371)⟩,⟨powerIntervalFromScaled (543113639041874091/1000000000000000000:ℚ) (4109947161921,4115157731896), powerIntervalFromScaled (287053324020966451/500000000000000000:ℚ) (4455982985283,4461118369873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654), powerIntervalFromScaled (104593961857/68526592000:ℚ) (25245732780653,25352713916315)⟩,⟨powerIntervalFromScaled (518806359169974091/1000000000000000000:ℚ) (3844773147431,3850013399827), powerIntervalFromScaled (275172724868166451/500000000000000000:ℚ) (4189903752483,4195100514912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151)⟩,⟨powerIntervalFromScaled (951160361296874091/1000000000000000000:ℚ) (9296595726166,9297561954837), powerIntervalFromScaled (493857239109966451/500000000000000000:ℚ) (9821549580599,9821801576761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25481261611434,25590325899371), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25588288592860,25698302808562)⟩,⟨powerIntervalFromScaled (545409027642202219/1000000000000000000:ℚ) (4135273176674,4140479610922), powerIntervalFromScaled (288268701753555943/500000000000000000:ℚ) (4483490925956,4488618650466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (25245732780653,25352713916315), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (521856144564102219/1000000000000000000:ℚ) (3877738911197,3882976856469), powerIntervalFromScaled (276770340691455943/500000000000000000:ℚ) (4225384460220,4230574396734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (955239016799002219/1000000000000000000:ℚ) (9354720120254,9355609301486), powerIntervalFromScaled (495978585935355943/500000000000000000:ℚ) (9883061915049,9883227564314)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25588288592860,25698302808562), powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25695559376001,25806527752661)⟩,⟨powerIntervalFromScaled (547684920058995371/1000000000000000000:ℚ) (4160432179382,4165634286379), powerIntervalFromScaled (578948614794549447/1000000000000000000:ℚ) (4510830063942,4515949937167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (63016237889/41115955200:ℚ) (25475233433554,25584244279371)⟩,⟨powerIntervalFromScaled (524890264782995371/1000000000000000000:ℚ) (3910622758228,3915858004286), powerIntervalFromScaled (556720267465549447/1000000000000000000:ℚ) (4260784392231,4265967095369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29829651261080,29978887978751)⟩,⟨powerIntervalFromScaled (959302397436695371/1000000000000000000:ℚ) (9412739632241,9413551392528), powerIntervalFromScaled (996184637403549447/1000000000000000000:ℚ) (9944473071527,9944551972499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25695559376001,25806527752661), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25803074049360,25915000826449)⟩,⟨powerIntervalFromScaled (549941288664881761/1000000000000000000:ℚ) (4185422526113,4190620120287), powerIntervalFromScaled (581340252378254941/1000000000000000000:ℚ) (4537998678435,4543110515512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (25475233433554,25584244279371), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973)⟩,⟨powerIntervalFromScaled (527908694420181761/1000000000000000000:ℚ) (3943422789549,3948654950797), powerIntervalFromScaled (559884180830654941/1000000000000000000:ℚ) (4296101590139,4301276659269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29829651261080,29978887978751), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (963350477172781761/1000000000000000000:ℚ) (9470652361661,9471386335987), powerIntervalFromScaled (1000396847000654941/1000000000000000000:ℚ) (10005772840590,10005781080475)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25803074049360,25915000826449), powerIntervalFromScaled (423373239517/274106368000:ℚ) (25910832701303,26023722124559)⟩,⟨powerIntervalFromScaled (22087124237884829/40000000000000000:ℚ) (4210242588629,4215435490321), powerIntervalFromScaled (291856143426944107/500000000000000000:ℚ) (4564995064201,4570098686566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973), powerIntervalFromScaled (316380493319/205579776000:ℚ) (25705863064946,25816923200438)⟩,⟨powerIntervalFromScaled (21236456327152829/40000000000000000:ℚ) (3976137122291,3981365819598), powerIntervalFromScaled (281516197220894107/500000000000000000:ℚ) (4331334111414,4336501152711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652)⟩,⟨powerIntervalFromScaled (38695329203312829/40000000000000000:ℚ) (9528456419068,9529112250880), powerIntervalFromScaled (502296886481594107/500000000000000000:ℚ) (10066888218820,10066983983296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (423373239517/274106368000:ℚ) (25910832701303,26023722124559), powerIntervalFromScaled (159066802061/102789888000:ℚ) (26018835420059,26132691741483)⟩,⟨powerIntervalFromScaled (55439534450771549/100000000000000000:ℚ) (4234890754288,4240078789702), powerIntervalFromScaled (586064688938444681/1000000000000000000:ℚ) (4591817531468,4596912766814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (25705863064946,25816923200438), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (53389838087201549/100000000000000000:ℚ) (4008763889496,4013988750178), powerIntervalFromScaled (566164881378344681/1000000000000000000:ℚ) (4366480029179,4371638655600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (97140063035411549/100000000000000000:ℚ) (9586149925944,9586727267125), powerIntervalFromScaled (1008775387710944681/1000000000000000000:ℚ) (10127896168280,10128079832298)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (26018835420059,26132691741483), powerIntervalFromScaled (50997964577/32892764160:ℚ) (26127082293724,26241909771567)⟩,⟨powerIntervalFromScaled (556592977061496101/1000000000000000000:ℚ) (4259365425912,4264548427076), powerIntervalFromScaled (588397429468965943/1000000000000000000:ℚ) (4618464405810,4623551088042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25937622557917,26050751625226)⟩,⟨powerIntervalFromScaled (536869587421196101/1000000000000000000:ℚ) (4041301239923,4046521897711), powerIntervalFromScaled (569281614834865943/1000000000000000000:ℚ) (4401537432024,4406687263281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691)⟩,⟨powerIntervalFromScaled (975402652284496101/1000000000000000000:ℚ) (9643731014606,9644229525451), powerIntervalFromScaled (1012941663781365943/1000000000000000000:ℚ) (10188794760845,10189066690594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (50997964577/32892764160:ℚ) (26127082293724,26241909771567), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26235573410255,26351376309015)⟩,⟨powerIntervalFromScaled (558770976435617269/1000000000000000000:ℚ) (4283665021682,4288842826400), powerIntervalFromScaled (288432851270361/488281250000000:ℚ) (4644934028043,4650011997235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25937622557917,26050751625226), powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199)⟩,⟨powerIntervalFromScaled (539825002854917269/1000000000000000000:ℚ) (4073747337847,4078963432866), powerIntervalFromScaled (1117934703359569/1953125000000000:ℚ) (4436504423822,4441645086361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (979389270281417269/1000000000000000000:ℚ) (9701197828123,9701617177308), powerIntervalFromScaled (31784142932124979/31250000000000000:ℚ) (10249582079080,10249942632010)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26235573410255,26351376309015), powerIntervalFromScaled (1279778510299/822319104000:ℚ) (26344308857476,26461091447888)⟩,⟨powerIntervalFromScaled (560929315568732833/1000000000000000000:ℚ) (4307787975025,4312960426835), powerIntervalFromScaled (593003809811095739/1000000000000000000:ℚ) (4671224754114,4676293856460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199), powerIntervalFromScaled (318979101067/205579776000:ℚ) (26170512792625,26285730496338)⟩,⟨powerIntervalFromScaled (542764602309032833/1000000000000000000:ℚ) (4106100362890,4111311541628), powerIntervalFromScaled (575467714656095739/1000000000000000000:ℚ) (4471379123557,4476510250527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981)⟩,⟨powerIntervalFromScaled (983360458861532833/1000000000000000000:ℚ) (9758548520234,9758888384791), powerIntervalFromScaled (1021228090620395739/1000000000000000000:ℚ) (10310256216169,10310705741019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1279778510299/822319104000:ℚ) (26344308857476,26461091447888), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26453288723077,26571055282106)⟩,⟨powerIntervalFromScaled (563067967509678687/1000000000000000000:ℚ) (4331732734509,4336899682637), powerIntervalFromScaled (595277391888543657/1000000000000000000:ℚ) (4697334954994,4702395042769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (26170512792625,26285730496338), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (545688361024578687/1000000000000000000:ℚ) (4138358509821,4143564425109), powerIntervalFromScaled (578537027976743657/1000000000000000000:ℚ) (4506159665135,4511280896367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (987316192649078687/1000000000000000000:ℚ) (9815781255258,9816041320548), powerIntervalFromScaled (1025348187041743657/1000000000000000000:ℚ) (10370815275809,10371354112633)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26453288723077,26571055282106), powerIntervalFromScaled (428202635391/274106368000:ℚ) (26562513094614,26681267905446)⟩,⟨powerIntervalFromScaled (70648363177115213/125000000000000000:ℚ) (4355497763739,4360659063051), powerIntervalFromScaled (298765598470915417/500000000000000000:ℚ) (4723263016582,4728313948094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (18839906173/12092928000:ℚ) (26404534646312,26521860753303)⟩,⟨powerIntervalFromScaled (68574531793415213/125000000000000000:ℚ) (4170519988392,4175720299373), powerIntervalFromScaled (290795240863765417/500000000000000000:ℚ) (4540844197233,4545955179211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925)⟩,⟨powerIntervalFromScaled (123907055796940213/125000000000000000:ℚ) (9872894208018,9873074167703), powerIntervalFromScaled (514726418044865417/500000000000000000:ℚ) (10431257372160,10431885852354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (428202635391/274106368000:ℚ) (26562513094614,26681267905446), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26671982059509,26791729411544)⟩,⟨powerIntervalFromScaled (567286102557770353/1000000000000000000:ℚ) (4379081541256,4384237052216), powerIntervalFromScaled (119953039278798213/200000000000000000:ℚ) (4749007339603,4754048979149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (26404534646312,26521860753303), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246)⟩,⟨powerIntervalFromScaled (551488257727570353/1000000000000000000:ℚ) (4202583023165,4207777395270), powerIntervalFromScaled (116925609932838213/200000000000000000:ℚ) (4575430883121,4580531268956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346)⟩,⟨powerIntervalFromScaled (995181194878370353/1000000000000000000:ℚ) (9929885563758,9929985119772), powerIntervalFromScaled (206708402174838213/200000000000000000:ℚ) (10491580629743,10492299076073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26671982059509,26791729411544), powerIntervalFromScaled (1289437302047/822319104000:ℚ) (26781695705050,26902439893896)⟩,⟨powerIntervalFromScaled (284682766153454351/500000000000000000:ℚ) (4402482560433,4407632149057), powerIntervalFromScaled (300989680891138249/500000000000000000:ℚ) (4774566339513,4779598557332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246), powerIntervalFromScaled (21438513921/13705318400:ℚ) (26639688993337,26759143332590)⟩,⟨powerIntervalFromScaled (277182173359154351/500000000000000000:ℚ) (4234545853343,4239733958263), powerIntervalFromScaled (293824852825838249/500000000000000000:ℚ) (4609917900504,4615007349910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346), powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241)⟩,⟨powerIntervalFromScaled (499545206550204351/500000000000000000:ℚ) (9986753518063,9986772380587), powerIntervalFromScaled (518807842308388249/500000000000000000:ℚ) (10551783183373,10552591909997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1289437302047/822319104000:ℚ) (26781695705050,26902439893896), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26891654118395,27013399445856)⟩,⟨powerIntervalFromScaled (571425168146058111/1000000000000000000:ℚ) (4425699329385,4430842867195), powerIntervalFromScaled (302086832378753279/500000000000000000:ℚ) (4799938446403,4804961118634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (26639688993337,26759143332590), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (557224496974758111/1000000000000000000:ℚ) (4266406732604,4271588248263), powerIntervalFromScaled (295327711832003279/500000000000000000:ℚ) (4644303441371,4649381620637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (1002984076088858111/1000000000000000000:ℚ) (10043434164214,10043496276787), powerIntervalFromScaled (520836915324953279/500000000000000000:ℚ) (10611863178080,10612762490581)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26891654118395,27013399445856), powerIntervalFromScaled (1294266697921/822319104000:ℚ) (27001857386569,27124608160641)⟩,⟨powerIntervalFromScaled (114692996732582247/200000000000000000:ℚ) (4448730370874,4453867734848), powerIntervalFromScaled (151587019270719103/250000000000000000:ℚ) (4825122104910,4830135113542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26875976705184,26997579167635)⟩,⟨powerIntervalFromScaled (112013736850702247/200000000000000000:ℚ) (4298163928942,4303338539472), powerIntervalFromScaled (148411294445569103/250000000000000000:ℚ) (4678585711833,4683652293793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972)⟩,⟨powerIntervalFromScaled (201372431798862247/200000000000000000:ℚ) (10099968694890,10100112055963), powerIntervalFromScaled (261429105603994103/250000000000000000:ℚ) (10671818769037,10672808964444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (1294266697921/822319104000:ℚ) (27001857386569,27124608160641), powerIntervalFromScaled (648340697929/411159552000:ℚ) (27112305596463,27236066131328)⟩,⟨powerIntervalFromScaled (575484952550493717/1000000000000000000:ℚ) (4471574222216,4476705294749), powerIntervalFromScaled (608502570633205893/1000000000000000000:ℚ) (4850115774127,4855119006955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26875976705184,26997579167635), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941)⟩,⟨powerIntervalFromScaled (562896884411993717/1000000000000000000:ℚ) (4329815724523,4334983120231), powerIntervalFromScaled (596618942194505893/1000000000000000000:ℚ) (4712762931976,4717817595989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657)⟩,⟨powerIntervalFromScaled (1010724637070393717/1000000000000000000:ℚ) (10156374206931,10156599081752), powerIntervalFromScaled (1049743433466105893/1000000000000000000:ℚ) (10731648121478,10732729488298)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (27112305596463,27236066131328), powerIntervalFromScaled (86606406253/54821273600:ℚ) (27222998834839,27347773450852)⟩,⟨powerIntervalFromScaled (577485048605823729/1000000000000000000:ℚ) (4494229435191,4499354104043), powerIntervalFromScaled (610637117393950117/1000000000000000000:ℚ) (4874917927515,4879911278094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941), powerIntervalFromScaled (324176316563/205579776000:ℚ) (27113398650494,27237169188862)⟩,⟨powerIntervalFromScaled (565709073407223729/1000000000000000000:ℚ) (4361360415517,4366520292865), powerIntervalFromScaled (599576691194950117/1000000000000000000:ℚ) (4746833335726,4751875767641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657), powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512)⟩,⟨powerIntervalFromScaled (1014571485672323729/1000000000000000000:ℚ) (10212648944668,10212955590349), powerIntervalFromScaled (1053754837459950117/1000000000000000000:ℚ) (10791349410643,10792522228885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (86606406253/54821273600:ℚ) (27222998834839,27347773450852), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27333937188329,27459730212014)⟩,⟨powerIntervalFromScaled (28973262286475491/50000000000000000:ℚ) (4516694575959,4521812734211), powerIntervalFromScaled (612751689460420717/1000000000000000000:ℚ) (4899527052818,4904510420418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (27113398650494,27237169188862), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (28425261364750491/50000000000000000:ℚ) (4392796311963,4397948373532), powerIntervalFromScaled (602518399182220717/1000000000000000000:ℚ) (4780795170687,4785825062819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (50920134012825491/50000000000000000:ℚ) (10268791162376,10269179827923), powerIntervalFromScaled (1057750608163920717/1000000000000000000:ℚ) (10850920821686,10852185362890)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27333937188329,27459730212014), powerIntervalFromScaled (1303925489669/822319104000:ℚ) (27445120743433,27571936507474)⟩,⟨powerIntervalFromScaled (290712758962487151/500000000000000000:ℚ) (4538968224978,4544079770984), powerIntervalFromScaled (614846259036634767/1000000000000000000:ℚ) (4923941651982,4928914941540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702)⟩,⟨powerIntervalFromScaled (285642661114737151/500000000000000000:ℚ) (4424121737619,4429265692088), powerIntervalFromScaled (605444040659434767/1000000000000000000:ℚ) (4814646698018,4819663749122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617)⟩,⟨powerIntervalFromScaled (511109098189687151/500000000000000000:ℚ) (10324799124197,10325270050536), powerIntervalFromScaled (1061730719450934767/1000000000000000000:ℚ) (10910360549622,10911717076885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (1303925489669/822319104000:ℚ) (27445120743433,27571936507474), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27556549586521,27684392429757)⟩,⟨powerIntervalFromScaled (14584145982428139/25000000000000000:ℚ) (4561048976913,4566153814253), powerIntervalFromScaled (77115099804404771/125000000000000000:ℚ) (4948160241080,4953123363152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14351233361543139/25000000000000000:ℚ) (4455335029820,4460470591934), powerIntervalFromScaled (76044198779167271/125000000000000000:ℚ) (4848386192297,4853390107537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617), powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403)⟩,⟨powerIntervalFromScaled (25650450242420639/25000000000000000:ℚ) (10380671104077,10381224524084), powerIntervalFromScaled (133211893162479771/125000000000000000:ℚ) (10969666799258,10971115567262)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27556549586521,27684392429757), powerIntervalFromScaled (1308754885543/822319104000:ℚ) (27668223803835,27797098071249)⟩,⟨powerIntervalFromScaled (292643092026166257/500000000000000000:ℚ) (4582935440569,4588033478004), powerIntervalFromScaled (309487640037763441/500000000000000000:ℚ) (4972181350222,4977134220938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621)⟩,⟨powerIntervalFromScaled (288398620170066257/500000000000000000:ℚ) (4486434539354,4491561429897), powerIntervalFromScaled (305623511306363441/500000000000000000:ℚ) (4882011941379,4887002432301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403), powerIntervalFromScaled (116771793373/68526592000:ℚ) (32132062849190,32303783868430)⟩,⟨powerIntervalFromScaled (514901047981866257/500000000000000000:ℚ) (10436405385700,10437041524228), powerIntervalFromScaled (534821929896813441/500000000000000000:ℚ) (11028837785113,11030379040153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1308754885543/822319104000:ℚ) (27668223803835,27797098071249), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27780143481486,27910053524201)⟩,⟨powerIntervalFromScaled (146796631624233271/250000000000000000:ℚ) (4604626238802,4609717390223), powerIntervalFromScaled (4968077411868069/8000000000000000:ℚ) (4996003523489,5000946064505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (144882254077008271/250000000000000000:ℚ) (4517418630309,4522536576072), powerIntervalFromScaled (4912994500864869/8000000000000000:ℚ) (4915522246274,4920499030779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (32132062849190,32303783868430), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (258392607758108271/250000000000000000:ℚ) (10492000262412,10492719336322), powerIntervalFromScaled (8588614696953669/8000000000000000:ℚ) (11087871731366,11089505711377)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27780143481486,27910053524201), powerIntervalFromScaled (437861427139/274106368000:ℚ) (27892308705459,28023258880727)⟩,⟨powerIntervalFromScaled (589066841036595883/1000000000000000000:ℚ) (4626120008448,4631204192832), powerIntervalFromScaled (623023960290575177/1000000000000000000:ℚ) (5019625318853,5024557457305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133)⟩,⟨powerIntervalFromScaled (582244638904295883/1000000000000000000:ℚ) (4548285679959,4553394413715), powerIntervalFromScaled (616985435131175177/1000000000000000000:ℚ) (4948915421026,4953878223338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (351614683993/205579776000:ℚ) (32393635198391,32567959793490)⟩,⟨powerIntervalFromScaled (1037322990852295883/1000000000000000000:ℚ) (10547454037161,10548256255345), powerIntervalFromScaled (1077494051566875177/1000000000000000000:ℚ) (11146766871787,11148493806372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (437861427139/274106368000:ℚ) (27892308705459,28023258880727), powerIntervalFromScaled (657999489677/411159552000:ℚ) (28004719561609,28136714232804)⟩,⟨powerIntervalFromScaled (295463551088015417/500000000000000000:ℚ) (4647415400252,4652492541613), powerIntervalFromScaled (78127263029103221/125000000000000000:ℚ) (5043045308107,5047966976563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (292472042380815417/500000000000000000:ℚ) (4579034078624,4584133339098), powerIntervalFromScaled (77478795649178221/125000000000000000:ℚ) (4982189792577,4987138343218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (32393635198391,32567959793490), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763)⟩,⟨powerIntervalFromScaled (520529875734615417/500000000000000000:ℚ) (10602765022433,10603650585849), powerIntervalFromScaled (135174434691090721/125000000000000000:ℚ) (11205521449671,11207341560128)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (28004719561609,28136714232804), powerIntervalFromScaled (110069031269/68526592000:ℚ) (28230278513222,28364375290857)⟩,⟨powerIntervalFromScaled (291660852677825261/500000000000000000:ℚ) (4560546361823,4565651353567), powerIntervalFromScaled (638387643008326619/1000000000000000000:ℚ) (5200941247176,5205788320326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (289090875722375261/500000000000000000:ℚ) (4502129455809,4507251853358), powerIntervalFromScaled (634913327498626619/1000000000000000000:ℚ) (5159762531129,5164629725086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (517667554931275261/500000000000000000:ℚ) (10518066576680,10518824680923), powerIntervalFromScaled (1098592641091626619/1000000000000000000:ℚ) (11465653564188,11467891463668)⟩⟩])

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (28230278513222,28364375290857), powerIntervalFromScaled (662828885551/411159552000:ℚ) (28456821020621,28593037431492)⟩,⟨powerIntervalFromScaled (2292391717105739/3906250000000000:ℚ) (4600808767066,4605901140965), powerIntervalFromScaled (128465010184891943/200000000000000000:ℚ) (5247732524318,5252556170855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (4557891386764603/7812500000000000:ℚ) (4561553024645,4566657707063), powerIntervalFromScaled (128115995149771943/200000000000000000:ℚ) (5226978231449,5231812342514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459)⟩,⟨powerIntervalFromScaled (8145624748952103/7812500000000000:ℚ) (10626182337293,10627103311406), powerIntervalFromScaled (221275019824231943/200000000000000000:ℚ) (11583986045734,11586416797840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662828885551/411159552000:ℚ) (28456821020621,28593037431492), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (295151051030937231/500000000000000000:ℚ) (4640257274152,4645336798459), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (294286616173587231/500000000000000000:ℚ) (4620474558309,4625560586424), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524940557740687231/500000000000000000:ℚ) (10733695512123,10734780007325), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T19Pack4Fast.wy smallRowParametersB9T19Pack4Fast.wz smallRowParametersB9T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6953753273129/8000000000000:ℚ),(4599449273129/8000000000000:ℚ),(-32213/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182)⟩,⟨powerIntervalFromScaled (203463867403466113/250000000000000000:ℚ) (7408005543872,7411173189179), powerIntervalFromScaled (226067813573712687/250000000000000000:ℚ) (8636619876707,8638423858526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1140572141831,1151883521647)⟩,⟨powerIntervalFromScaled (191341692841841113/250000000000000000:ℚ) (6773950595141,6777711196951), powerIntervalFromScaled (215995012758362687/250000000000000000:ℚ) (8081834959829,8084287821658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (185611286163866113/250000000000000000:ℚ) (6480477495786,6484484393964), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182), powerIntervalFromScaled (16410832111/51394944000:ℚ) (811451283822,820767874833)⟩,⟨powerIntervalFromScaled (172228138982178619/200000000000000000:ℚ) (8043176324035,8045672422733), powerIntervalFromScaled (906379785967296449/1000000000000000000:ℚ) (8665969519522,8667737731624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1140572141831,1151883521647), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1330777601408,1343033424645)⟩,⟨powerIntervalFromScaled (161782827985938619/200000000000000000:ℚ) (7342580907904,7345813429238), powerIntervalFromScaled (858202676650196449/1000000000000000000:ℚ) (8003235602806,8005776094511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (811451283822,820767874833), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (871652474131740109/1000000000000000000:ℚ) (8186587266367,8188921651118), powerIntervalFromScaled (114526329161565071/125000000000000000:ℚ) (8803220826628,8804819894590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1330777601408,1343033424645), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1537086759408,1550226680282)⟩,⟨powerIntervalFromScaled (815830804390040109/1000000000000000000:ℚ) (7434210399872,7437351828956), powerIntervalFromScaled (108034750191740071/125000000000000000:ℚ) (8085895007572,8088343313238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (785945909359440109/1000000000000000000:ℚ) (7040876850130,7044397690803), powerIntervalFromScaled (104763555891115071/125000000000000000:ℚ) (7731744360933,7734579015283)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1073329982306,1084273937849)⟩,⟨powerIntervalFromScaled (887643721759678621/1000000000000000000:ℚ) (8406270917475,8408350668223), powerIntervalFromScaled (14231958786387107/15625000000000000:ℚ) (8728230913458,8729922777063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1537086759408,1550226680282), powerIntervalFromScaled (90542764111/205579776000:ℚ) (1646347059040,1659902804117)⟩,⟨powerIntervalFromScaled (830080835132878621/1000000000000000000:ℚ) (7624108301236,7627055849685), powerIntervalFromScaled (13364008515280857/15625000000000000:ℚ) (7963789737107,7966373793347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1073329982306,1084273937849), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (889683102423084417/1000000000000000000:ℚ) (8434418248206,8436464778479), powerIntervalFromScaled (912729394754662577/1000000000000000000:ℚ) (8754540952142,8756200362622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90542764111/205579776000:ℚ) (1646347059040,1659902804117), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1759712122547,1773664348828)⟩,⟨powerIntervalFromScaled (830417942887884417/1000000000000000000:ℚ) (7628618796638,7631561657464), powerIntervalFromScaled (855427687081262577/1000000000000000000:ℚ) (7965568454628,7968150552405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1270289877287,1282259738742)⟩,⟨powerIntervalFromScaled (89068096959371873/100000000000000000:ℚ) (8448201454874,8450231668931), powerIntervalFromScaled (228394413123277863/250000000000000000:ℚ) (8766394759489,8768039511646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1759712122547,1773664348828), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1877206877583,1891534880558)⟩,⟨powerIntervalFromScaled (82975345541211873/100000000000000000:ℚ) (7619728767243,7622680863577), powerIntervalFromScaled (213640327325127863/250000000000000000:ℚ) (7953819833677,7956414856838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1270289877287,1282259738742), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (445319531681906591/500000000000000000:ℚ) (8447622476180,8449653376262), powerIntervalFromScaled (91339205698793903/100000000000000000:ℚ) (8763800762703,8765448724526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1877206877583,1891534880558), powerIntervalFromScaled (24722579197/51394944000:ℚ) (1998855663984,2013537402874)⟩,⟨powerIntervalFromScaled (414045020793406591/500000000000000000:ℚ) (7597488580726,7600463716828), powerIntervalFromScaled (85270035695833903/100000000000000000:ℚ) (7928602551442,7931225234237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445)⟩,⟨powerIntervalFromScaled (222389851365419511/250000000000000000:ℚ) (8432710154847,8434758704887), powerIntervalFromScaled (912174847227279907/1000000000000000000:ℚ) (8746794257652,8748463235292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (1998855663984,2013537402874), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2124682264067,2139694385921)⟩,⟨powerIntervalFromScaled (206357652553519511/250000000000000000:ℚ) (7561973802084,7564985537534), powerIntervalFromScaled (849848045581979907/1000000000000000000:ℚ) (7890000382782,7892665185199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2523841176546,2539685395194)⟩,⟨powerIntervalFromScaled (196357877321694511/250000000000000000:ℚ) (7034165393761,7037692441753), powerIntervalFromScaled (812087985978479907/1000000000000000000:ℚ) (7384582652366,7387773619057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (443722154821254619/500000000000000000:ℚ) (8403520234544,8405603224557), powerIntervalFromScaled (227482148062565939/250000000000000000:ℚ) (8715437431944,8717145035394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2124682264067,2139694385921), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2254709930571,2270027793299)⟩,⟨powerIntervalFromScaled (410889161877454619/500000000000000000:ℚ) (7513285268089,7516346792861), powerIntervalFromScaled (211501969331565939/250000000000000000:ℚ) (7838122299226,7840843283255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2523841176546,2539685395194), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (389782587892404619/500000000000000000:ℚ) (6957768559952,6961365621539), powerIntervalFromScaled (201522996519590939/250000000000000000:ℚ) (7305296497421,7308565619786)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085)⟩,⟨powerIntervalFromScaled (55268524688330551/62500000000000000:ℚ) (8360135437484,8362269348634), powerIntervalFromScaled (22666405181818357/25000000000000000:ℚ) (8669819471073,8671582980562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2254709930571,2270027793299), powerIntervalFromScaled (21447573893/41115955200:ℚ) (2388961412473,2404559106894)⟩,⟨powerIntervalFromScaled (51071038414524301/62500000000000000:ℚ) (7451549239012,7454673249424), powerIntervalFromScaled (21029591514208357/25000000000000000:ℚ) (7773102646345,7775893353194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2833187127531,2849475438401)⟩,⟨powerIntervalFromScaled (48290311342605551/62500000000000000:ℚ) (6867984363623,6871662180170), powerIntervalFromScaled (19976175922665857/25000000000000000:ℚ) (7212483486561,7215842541331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (5500741266934937/6250000000000000:ℚ) (8302665626078,8304866496431), powerIntervalFromScaled (902360973979815623/1000000000000000000:ℚ) (8610056752420,8611892985545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21447573893/41115955200:ℚ) (2388961412473,2404559106894), powerIntervalFromScaled (404486717/755808000:ℚ) (2527458978905,2543309349871)⟩,⟨powerIntervalFromScaled (5071932528537437/6250000000000000:ℚ) (7376917631684,7380116207227), powerIntervalFromScaled (835379533287615623/1000000000000000000:ℚ) (7695101404971,7697974733251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2833187127531,2849475438401), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (2389607370197781/3125000000000000:ℚ) (6765025878914,6768794241691), powerIntervalFromScaled (790956961781815623/1000000000000000000:ℚ) (7106361665306,7109821463491)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (430774157067423787/500000000000000000:ℚ) (8048722601983,8051212513792), powerIntervalFromScaled (225893260366260907/250000000000000000:ℚ) (8626908005910,8628723792786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2527458978905,2543309349871), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2817279174252,2833548549479)⟩,⟨powerIntervalFromScaled (395087591694923787/500000000000000000:ℚ) (7096132819023,7099602208969), powerIntervalFromScaled (208781616690335907/250000000000000000:ℚ) (7691706076866,7694582976109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3334026846955,3350714421979)⟩,⟨powerIntervalFromScaled (369229298069923787/500000000000000000:ℚ) (6429853898193,6433901391937), powerIntervalFromScaled (197088105803085907/250000000000000000:ℚ) (7072301637902,7075793293277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (105890446887004791/125000000000000000:ℚ) (7853183565034,7855888288600), powerIntervalFromScaled (888838876464573797/1000000000000000000:ℚ) (8422762747184,8424823049935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2817279174252,2833548549479), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3124339878253,3140905177071)⟩,⟨powerIntervalFromScaled (96646508275379791/125000000000000000:ℚ) (6874810012329,6878481748069), powerIntervalFromScaled (817596446427173797/1000000000000000000:ℚ) (7457658001755,7460775861590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3334026846955,3350714421979), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745)⟩,⟨powerIntervalFromScaled (89538935154454791/125000000000000000:ℚ) (6150896252200,6155157142270), powerIntervalFromScaled (765921679156873797/1000000000000000000:ℚ) (6781105628856,6784859996530)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3124339878253,3140905177071), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3790828744373,3807579761629)⟩,⟨powerIntervalFromScaled (89760944631286419/125000000000000000:ℚ) (6173123732201,6177368268683), powerIntervalFromScaled (100453880549295371/125000000000000000:ℚ) (7272832787356,7276133557848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (81267966034473919/125000000000000000:ℚ) (5341036322647,5345811486969), powerIntervalFromScaled (93348736064307871/125000000000000000:ℚ) (6535791184927,6539753082961)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3790828744373,3807579761629), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (374303562781462769/500000000000000000:ℚ) (6558970414547,6562913256753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9315635758077,9318638029251)⟩,⟨powerIntervalFromScaled (1958261970749/10000000000000:ℚ) (930088166371,933241141954), powerIntervalFromScaled (324050359146976213/500000000000000000:ℚ) (5316606442290,5321394526777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9315635758077,9318638029251), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14498494648165,14523107328434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110815325165058887/250000000000000000:ℚ) (3057153652535,3062320503441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (512913172278115623/1000000000000000000:ℚ) (3781323076391,3786566632786)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323625209282096209/1000000000000000000:ℚ) (1933380737487,1937913191368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14498494648165,14523107328434), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17558862206783,17604058070662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (387288015885496209/1000000000000000000:ℚ) (2511433924901,2516383404755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18654784312258,18707972254640)⟩,⟨powerIntervalFromScaled (68597177997282697/1000000000000000000:ℚ) (201808400599,202933873516), powerIntervalFromScaled (171062201979097427/500000000000000000:ℚ) (2096441308521,2101113594911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17558862206783,17604058070662), powerIntervalFromScaled (69242860141/51394944000:ℚ) (19209036284773,19266380048072)⟩,⟨powerIntervalFromScaled (131813165506682697/1000000000000000000:ℚ) (522532717579,524735030345), powerIntervalFromScaled (198982591650697427/500000000000000000:ℚ) (2612918937849,2617920645794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18654784312258,18707972254640), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (34301060096740771/250000000000000000:ℚ) (553951101675,556239552841), powerIntervalFromScaled (431944822930669573/1000000000000000000:ℚ) (2944131236089,2949265372956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (19209036284773,19266380048072), powerIntervalFromScaled (720253777/513949440:ℚ) (20940047976777,21010835562646)⟩,⟨powerIntervalFromScaled (48157359409615771/250000000000000000:ℚ) (908054673067,911164082190), powerIntervalFromScaled (478866935743769573/1000000000000000000:ℚ) (3421324249855,3426557040102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (126809277695290771/250000000000000000:ℚ) (3720524596605,3725769895949), powerIntervalFromScaled (823588798457769573/1000000000000000000:ℚ) (7537408335597,7540445247864)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (65045780978721549/125000000000000000:ℚ) (3861623285327,3866862408558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20940047976777,21010835562646), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22752504808393,22838074493478)⟩,⟨powerIntervalFromScaled (250661117725841411/1000000000000000000:ℚ) (1332592796667,1336425292897), powerIntervalFromScaled (69657318586396549/125000000000000000:ℚ) (4266786505258,4271967940326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (592538895469741411/1000000000000000000:ℚ) (4665891220495,4670962138716), powerIntervalFromScaled (116357914866471549/125000000000000000:ℚ) (9009041205192,9010380933586)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23377547443971,23468371830305)⟩,⟨powerIntervalFromScaled (333655561065095951/1000000000000000000:ℚ) (2021279584105,2025889751817), powerIntervalFromScaled (252488970081420529/500000000000000000:ℚ) (3696411856906,3701657456719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22752504808393,22838074493478), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23689459846581,23782935378259)⟩,⟨powerIntervalFromScaled (370243920461795951/1000000000000000000:ℚ) (2352071197888,2356926767542), powerIntervalFromScaled (268217147479120529/500000000000000000:ℚ) (4036529247735,4041750545356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (740626256056895951/1000000000000000000:ℚ) (6457364714232,6461390216893), powerIntervalFromScaled (462478206381170529/500000000000000000:ℚ) (8925889928690,8927335244425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23377547443971,23468371830305), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (368306525759490937/1000000000000000000:ℚ) (2334164827970,2339008902224), powerIntervalFromScaled (136362050321600219/250000000000000000:ℚ) (4135705819539,4140912181214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23689459846581,23782935378259), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24646995573955,24748726926193)⟩,⟨powerIntervalFromScaled (399497766020490937/1000000000000000000:ℚ) (2627589027354,2632597814981), powerIntervalFromScaled (142796416084350219/250000000000000000:ℚ) (4422997611677,4428141862553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (784597993897490937/1000000000000000000:ℚ) (7023294651740,7026831734564), powerIntervalFromScaled (243735976118075219/250000000000000000:ℚ) (9637125067525,9637632647019)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606)⟩,⟨powerIntervalFromScaled (40249586675331549/100000000000000000:ℚ) (2656361577004,2661383911582), powerIntervalFromScaled (585493565175061673/1000000000000000000:ℚ) (4585300959268,4590398252832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24646995573955,24748726926193), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25625182867029,25735525019653)⟩,⟨powerIntervalFromScaled (42801163177291549/100000000000000000:ℚ) (2905162600214,2910284035745), powerIntervalFromScaled (605227544679761673/1000000000000000000:ℚ) (4812139137866,4817157151828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (82814156603571549/100000000000000000:ℚ) (7598177167358,7601151591505), powerIntervalFromScaled (1024541796230261673/1000000000000000000:ℚ) (10358953853870,10359475157683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (436213488669458111/1000000000000000000:ℚ) (2986607337005,2991754481306), powerIntervalFromScaled (625102607546065943/1000000000000000000:ℚ) (5044038501870,5048959722885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25625182867029,25735525019653), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26624091580174,26743404460089)⟩,⟨powerIntervalFromScaled (455773884343958111/1000000000000000000:ℚ) (3183664256907,3188860670633), powerIntervalFromScaled (638546898321165943/1000000000000000000:ℚ) (5202831251106,5207677389586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (871246374319058111/1000000000000000000:ℚ) (8181032156101,8183372871917), powerIntervalFromScaled (1073738149393165943/1000000000000000000:ℚ) (11090295128564,11091932924634)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (161861254817/102789888000:ℚ) (27030345509890,27153356534657)⟩,⟨powerIntervalFromScaled (25312544753355491/50000000000000000:ℚ) (3709992404997,3715237863058), powerIntervalFromScaled (152305728621119103/250000000000000000:ℚ) (4858481303861,4863481223645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26624091580174,26743404460089), powerIntervalFromScaled (324274239067/205579776000:ℚ) (27131338027269,27255272773724)⟩,⟨powerIntervalFromScaled (25978726013150491/50000000000000000:ℚ) (3853068045446,3858307755103), powerIntervalFromScaled (154853634597794103/250000000000000000:ℚ) (4977321911798,4982272567206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (47535171805705491/50000000000000000:ℚ) (9290091221557,9291066040233), powerIntervalFromScaled (265666249784894103/250000000000000000:ℚ) (10924327955605,10925706165399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (27030345509890,27153356534657), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230)⟩,⟨powerIntervalFromScaled (130849674275608271/250000000000000000:ℚ) (3894446244228,3899682867548), powerIntervalFromScaled (628029693612234767/1000000000000000000:ℚ) (5078479267525,5083384800839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (27131338027269,27255272773724), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27643790577984,27772439002073)⟩,⟨powerIntervalFromScaled (133374487210083271/250000000000000000:ℚ) (4004385112083,4009610509720), powerIntervalFromScaled (634896508496534767/1000000000000000000:ℚ) (5159563436549,5164430726654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (243143273531908271/250000000000000000:ℚ) (9603008136417,9603562448995), powerIntervalFromScaled (1086286831384034767/1000000000000000000:ℚ) (11279320327805,11281258095684)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230), powerIntervalFromScaled (3231915337/2015488000:ℚ) (28127081505712,28260215499587)⟩,⟨powerIntervalFromScaled (270212415371725261/500000000000000000:ℚ) (4080342484472,4085557606920), powerIntervalFromScaled (646719622176575177/1000000000000000000:ℚ) (5300111490380,5304908208139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27643790577984,27772439002073), powerIntervalFromScaled (65967854837/41115955200:ℚ) (28161457690792,28294912206200)⟩,⟨powerIntervalFromScaled (273614403496575261/500000000000000000:ℚ) (4155386215367,4160589207669), powerIntervalFromScaled (650189292837875177/1000000000000000000:ℚ) (5341581574151,5346356448289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (497164512887675261/500000000000000000:ℚ) (9917502460104,9917619525928), powerIntervalFromScaled (1109800263605475177/1000000000000000000:ℚ) (11636185943632,11638702318856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (28127081505712,28260215499587), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (278664075285487231/500000000000000000:ℚ) (4267562795442,4272744065624), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (28161457690792,28294912206200), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (280382884539487231/500000000000000000:ℚ) (4305958590230,4311131454741), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (507985014582887231/500000000000000000:ℚ) (10233132013696,10233468532738), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1305900946457,1318040716240)⟩,⟨powerIntervalFromScaled (98825434384290771/250000000000000000:ℚ) (2587485424068,2592474579346), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (212883897207529513/500000000000000000:ℚ) (2883004516576,2888118398319), powerIntervalFromScaled (674605011741596209/1000000000000000000:ℚ) (5636246818508,5640853482448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1305900946457,1318040716240), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (257400828518429513/500000000000000000:ℚ) (3801619740370,3806862403679), powerIntervalFromScaled (751672114173596209/1000000000000000000:ℚ) (6598123196019,6602033585757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (243507777663029513/500000000000000000:ℚ) (3506455464510,3511695473260), powerIntervalFromScaled (735603983117296209/1000000000000000000:ℚ) (6393680856097,6397757010006)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693)⟩,⟨powerIntervalFromScaled (139071429415691113/250000000000000000:ℚ) (4255940870656,4261124588305), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (17606697611/34263296000:ℚ) (2311358376190,2326798635269)⟩,⟨powerIntervalFromScaled (161968815001291113/250000000000000000:ℚ) (5313912611651,5318702111044), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (562527146445318721/1000000000000000000:ℚ) (4325673667786,4330842026446), powerIntervalFromScaled (155532505169687687/250000000000000000:ℚ) (5009137649860,5014074426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17606697611/34263296000:ℚ) (2311358376190,2326798635269), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2550216814284,2566105347173)⟩,⟨powerIntervalFromScaled (656518292635718721/1000000000000000000:ℚ) (5417487225789,5422220932813), powerIntervalFromScaled (178400088370812687/250000000000000000:ℚ) (6117015164994,6121300762473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (621631858354818721/1000000000000000000:ℚ) (5003296210946,5008235557349), powerIntervalFromScaled (170607191680812687/250000000000000000:ℚ) (5731712718854,5736260123654)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2550216814284,2566105347173), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2801942040718,2818192772738)⟩,⟨powerIntervalFromScaled (132279641024078619/200000000000000000:ℚ) (5476242257815,5480943058234), powerIntervalFromScaled (717238209404896449/1000000000000000000:ℚ) (6162491062658,6166743436236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (124526958949758619/200000000000000000:ℚ) (5015058796871,5019992958695), powerIntervalFromScaled (682399115268296449/1000000000000000000:ℚ) (5731349962225,5735897596511)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430)⟩,⟨powerIntervalFromScaled (578649664575240109/1000000000000000000:ℚ) (4507437635591,4512558495914), powerIntervalFromScaled (608729698654477007/1000000000000000000:ℚ) (4852752979669,4857755170287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2801942040718,2818192772738), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2932664410699,2949062002916)⟩,⟨powerIntervalFromScaled (675947272126640109/1000000000000000000:ℚ) (5652589411001,5657186092782), powerIntervalFromScaled (704914746931877007/1000000000000000000:ℚ) (6008866788287,6013229456735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (144281630150979523/250000000000000000:ℚ) (4490165726443,4495291555933), powerIntervalFromScaled (75853074764952571/125000000000000000:ℚ) (4830646603352,4835657467022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2932664410699,2949062002916), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3066644664864,3083165265880)⟩,⟨powerIntervalFromScaled (168861458273229523/250000000000000000:ℚ) (5646482441440,5651082861281), powerIntervalFromScaled (88011165075602571/125000000000000000:ℚ) (5998620543683,6002990371066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3066644664864,3083165265880), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3203896061605,3220515063626)⟩,⟨powerIntervalFromScaled (674019609181978621/1000000000000000000:ℚ) (5629123939619,5633734933154), powerIntervalFromScaled (10974074288005857/15625000000000000:ℚ) (5976933225570,5981318123388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3203896061605,3220515063626), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3344431647767,3361123696201)⟩,⟨powerIntervalFromScaled (671672008150584417/1000000000000000000:ℚ) (5600587917601,5605216127698), powerIntervalFromScaled (699672786824762577/1000000000000000000:ℚ) (5943890141348,5948297785124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3344431647767,3361123696201), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3488264266098,3505003268849)⟩,⟨powerIntervalFromScaled (66840661658301873/100000000000000000:ℚ) (5560971475861,5565623244153), powerIntervalFromScaled (174022339194627863/250000000000000000:ℚ) (5899599425925,5904037147686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656)⟩,⟨powerIntervalFromScaled (61898184340231873/100000000000000000:ℚ) (4972258147407,4977210985083), powerIntervalFromScaled (162228503115402863/250000000000000000:ℚ) (5326327435004,5331110397486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3488264266098,3505003268849), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3635406562292,3652165698775)⟩,⟨powerIntervalFromScaled (332113605998356591/500000000000000000:ℚ) (5510394859214,5515076118775), powerIntervalFromScaled (69159461810683903/100000000000000000:ℚ) (5844192115182,5848666797177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (306251104822856591/500000000000000000:ℚ) (4896621617251,4901606172659), powerIntervalFromScaled (64216606659993903/100000000000000000:ℚ) (5245840646168,5250665251458)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (139082351871744511/250000000000000000:ℚ) (4256427762308,4261611378329), powerIntervalFromScaled (584143383479379907/1000000000000000000:ℚ) (4569906809999,4575008913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3635406562292,3652165698775), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3785870991667,3802622721549)⟩,⟨powerIntervalFromScaled (164784444162819511/250000000000000000:ℚ) (5449001589355,5453717758515), powerIntervalFromScaled (686192955751179907/1000000000000000000:ℚ) (5777822293288,5782340262930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4326932392611,4343440096957)⟩,⟨powerIntervalFromScaled (151264009777619511/250000000000000000:ℚ) (4810152968924,4815171744218), powerIntervalFromScaled (634454216864579907/1000000000000000000:ℚ) (5154328683239,5159198497415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (274781294979504619/500000000000000000:ℚ) (4181224983859,4186423350925), powerIntervalFromScaled (144251931012790939/250000000000000000:ℚ) (4488819490027,4493945702861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3785870991667,3802622721549), powerIntervalFromScaled (263954041/403097600:ℚ) (3939669825496,3956385897176)⟩,⟨powerIntervalFromScaled (326571256683604619/500000000000000000:ℚ) (5376958676871,5381714554201), powerIntervalFromScaled (169972251141565939/250000000000000000:ℚ) (5700667317230,5705234243321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4326932392611,4343440096957), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (298323659435104619/500000000000000000:ℚ) (4713089438120,4718143986570), powerIntervalFromScaled (156445716117965939/250000000000000000:ℚ) (5052036006325,5056953614266)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3939669825496,3956385897176), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (39387807185761801/62500000000000000:ℚ) (5104120955370,5109014592787), powerIntervalFromScaled (680308691985315623/1000000000000000000:ℚ) (5705793822328,5710357541442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (235664475583073787/500000000000000000:ℚ) (3343159115268,3348382620983), powerIntervalFromScaled (568472813584273797/1000000000000000000:ℚ) (4392431493952,4397583648068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4933150776915,4949020794288)⟩,⟨powerIntervalFromScaled (289313979454473787/500000000000000000:ℚ) (4507191355111,4512312286953), powerIntervalFromScaled (673592473140073797/1000000000000000000:ℚ) (5623928548839,5628542692264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335)⟩,⟨powerIntervalFromScaled (253224600402123787/500000000000000000:ℚ) (3712109439319,3717354868895), powerIntervalFromScaled (612038565309473797/1000000000000000000:ℚ) (4891223462385,4896210218158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (52765858769598919/125000000000000000:ℚ) (2847163471055,2852264619723), powerIntervalFromScaled (64407114853132871/125000000000000000:ℚ) (3806517801144,3811760225773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4933150776915,4949020794288), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5663629688237,5678284467315)⟩,⟨powerIntervalFromScaled (66377135810211419/125000000000000000:ℚ) (3977290021734,3982518589954), powerIntervalFromScaled (77843744316020371/125000000000000000:ℚ) (5016409961827,5021343525583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247)⟩,⟨powerIntervalFromScaled (55902808348561419/125000000000000000:ℚ) (3097029582757,3102206542798), powerIntervalFromScaled (68806393225895371/125000000000000000:ℚ) (4191075929278,4196272473016)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5663629688237,5678284467315), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (280663515588262769/500000000000000000:ℚ) (4312237725652,4317409169003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (238670019929512769/500000000000000000:ℚ) (3405445404449,3410676516481)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (796751069/755808000:ℚ) (11224718622992,11230641776490)⟩,⟨powerIntervalFromScaled (4625822351/1000000000000:ℚ) (3972511682,4017086657), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11224718622992,11230641776490), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13532771309124,13551478555537)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174043530088615623/1000000000000000000:ℚ) (783296747703,786144491864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761)⟩,⟨powerIntervalFromScaled (36820019424378621/1000000000000000000:ℚ) (81531954784,82092601637), powerIntervalFromScaled (386910915411015623/1000000000000000000:ℚ) (2507872737965,2512820280270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (18134118750466113/250000000000000000:ℚ) (218908480648,220103809271), powerIntervalFromScaled (54499157427240071/125000000000000000:ℚ) (2984411244949,2989557737956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13532771309124,13551478555537), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44146062851552571/125000000000000000:ℚ) (2195740612581,2200489095381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (47496921332791113/250000000000000000:ℚ) (889971999164,893045084212), powerIntervalFromScaled (76057735823752571/125000000000000000:ℚ) (4849643435206,4854646854483)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (242414998872494803/1000000000000000000:ℚ) (1269218583100,1272957193779), powerIntervalFromScaled (450813502502996209/1000000000000000000:ℚ) (3133319194634,3138504718364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17438864315074,17483203852847)⟩,⟨powerIntervalFromScaled (160154728576594803/1000000000000000000:ℚ) (693930401337,696573473691), powerIntervalFromScaled (375202594103996209/1000000000000000000:ℚ) (2398096576442,2402980804789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (653290506407296209/1000000000000000000:ℚ) (5378733434579,5383488350148)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (331199866589213803/1000000000000000000:ℚ) (1999646543676,2004238100091), powerIntervalFromScaled (111285580736685317/250000000000000000:ℚ) (3076069168975,3081240907075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17438864315074,17483203852847), powerIntervalFromScaled (134919822691/102789888000:ℚ) (18142392480340,18191805817506)⟩,⟨powerIntervalFromScaled (256130805667713803/1000000000000000000:ℚ) (1375159443577,1379052572279), powerIntervalFromScaled (93366756652660317/250000000000000000:ℚ) (2381955606462,2386829928933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789)⟩,⟨powerIntervalFromScaled (532157734100513803/1000000000000000000:ℚ) (3989740604614,3994967748455), powerIntervalFromScaled (165837806734735317/250000000000000000:ℚ) (5499812597273,5504499943932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (177413382358329513/500000000000000000:ℚ) (2210774236588,2215533689857), powerIntervalFromScaled (18928580784051339/40000000000000000:ℚ) (3362658369382,3367884432706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (18142392480340,18191805817506), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18861065250536,18915791169749)⟩,⟨powerIntervalFromScaled (141838678421829513/500000000000000000:ℚ) (1595779654434,1599958114855), powerIntervalFromScaled (16227824730235339/40000000000000000:ℚ) (2687177486689,2692213837680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (285680509207429513/500000000000000000:ℚ) (4424975638974,4430119368018), powerIntervalFromScaled (28305738687935339/40000000000000000:ℚ) (6042778128282,6047116926067)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (188562906337661281/500000000000000000:ℚ) (2416022581982,2420917630202), powerIntervalFromScaled (249994573275797427/500000000000000000:ℚ) (3643339592399,3648585061922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18861065250536,18915791169749), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19594933757510,19655214586015)⟩,⟨powerIntervalFromScaled (155056820808611281/500000000000000000:ℚ) (1816931775380,1821352448868), powerIntervalFromScaled (218424318547847427/500000000000000000:ℚ) (2992943774315,2998092784916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (304858026288061281/500000000000000000:ℚ) (4864210842674,4869208481519), powerIntervalFromScaled (375564242549997427/500000000000000000:ℚ) (6591173440960,6595089615326)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (422449259598308739/1000000000000000000:ℚ) (2850331378561,2855433678469), powerIntervalFromScaled (48983239327658327/100000000000000000:ℚ) (3536036028042,3541277851811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19594933757510,19655214586015), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19967582192628,20030732445034)⟩,⟨powerIntervalFromScaled (359793045059708739/1000000000000000000:ℚ) (2255989796852,2260781370631), powerIntervalFromScaled (42896470184218327/100000000000000000:ℚ) (2914590325455,2919714901779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435)⟩,⟨powerIntervalFromScaled (671577143282508739/1000000000000000000:ℚ) (5599435753498,5604064654385), powerIntervalFromScaled (74951148618228327/100000000000000000:ℚ) (6570515301035,6574448608564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (433081031302882697/1000000000000000000:ℚ) (2955418639895,2960556318000), powerIntervalFromScaled (501724973388532937/1000000000000000000:ℚ) (3661778531352,3667024170210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19967582192628,20030732445034), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20344048409938,20410129978921)⟩,⟨powerIntervalFromScaled (372685164091182697/1000000000000000000:ℚ) (2374695371898,2379565187905), powerIntervalFromScaled (443186044371932937/1000000000000000000:ℚ) (3056397638291,3061564290405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (690658991939882697/1000000000000000000:ℚ) (5832679138842,5837161407104), powerIntervalFromScaled (770067217368532937/1000000000000000000:ℚ) (6834633435933,6838340824968)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (88674259026561309/200000000000000000:ℚ) (3058258747203,3063425888209), powerIntervalFromScaled (513278837202869573/1000000000000000000:ℚ) (3785250434276,3790493829947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20344048409938,20410129978921), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20724338601216,20793413811280)⟩,⟨powerIntervalFromScaled (77058174323161309/200000000000000000:ℚ) (2492591724744,2497530871075), powerIntervalFromScaled (457124760607169573/1000000000000000000:ℚ) (3197418401675,3202617592422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (141904100610581309/200000000000000000:ℚ) (6066139809065,6070462004507), powerIntervalFromScaled (790407894345469573/1000000000000000000:ℚ) (7099177143549,7102643680973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2266588373639519/5000000000000000:ℚ) (3158703680066,3163894837593), powerIntervalFromScaled (524491404585004853/1000000000000000000:ℚ) (3906294937019,3911530560904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20724338601216,20793413811280), powerIntervalFromScaled (144578614439/102789888000:ℚ) (21108458915787,21180590520858)⟩,⟨powerIntervalFromScaled (1988039637254519/5000000000000000:ℚ) (2609502938801,2614502981380), powerIntervalFromScaled (470778414726304853/1000000000000000000:ℚ) (3337472554146,3342695283504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3640797739511019/5000000000000000:ℚ) (6299648192453,6303797481734), powerIntervalFromScaled (810531200214704853/1000000000000000000:ℚ) (7363971223381,7367182624710)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (59524394731132353/125000000000000000:ℚ) (3393554486817,3398784273049), powerIntervalFromScaled (517013346732165429/1000000000000000000:ℚ) (3825433334446,3830674753130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (21108458915787,21180590520858), powerIntervalFromScaled (193576385231/137053184000:ℚ) (21301957279523,21375640748368)⟩,⟨powerIntervalFromScaled (52863931788844853/125000000000000000:ℚ) (2854874985869,2859978928194), powerIntervalFromScaled (464542032861065429/1000000000000000000:ℚ) (3273268600492,3278481600712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646)⟩,⟨powerIntervalFromScaled (94981419983994853/125000000000000000:ℚ) (6702963262508,6706785130376), powerIntervalFromScaled (807555065288865429/1000000000000000000:ℚ) (7324618294733,7327868483174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (60129231447146023/125000000000000000:ℚ) (3443898642661,3449133638102), powerIntervalFromScaled (522234490626090953/1000000000000000000:ℚ) (3881834679878,3887072310548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (193576385231/137053184000:ℚ) (21301957279523,21375640748368), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21496415461171,21571666642234)⟩,⟨powerIntervalFromScaled (53622996820508523/125000000000000000:ℚ) (2914781069083,2919905708503), powerIntervalFromScaled (471018964865290953/1000000000000000000:ℚ) (3339956853907,3345179924131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (96142864760808523/125000000000000000:ℚ) (6822687320133,6826405245569), powerIntervalFromScaled (817309211205790953/1000000000000000000:ℚ) (7453841961994,7456963664824)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (60723185029698787/125000000000000000:ℚ) (3493562491853,3498801598412), powerIntervalFromScaled (527368690324926843/1000000000000000000:ℚ) (3937548481835,3942781224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21496415461171,21571666642234), powerIntervalFromScaled (585558551567/411159552000:ℚ) (21691834217743,21768669012486)⟩,⟨powerIntervalFromScaled (54372915211073787/125000000000000000:ℚ) (2974346790941,2979490269646), powerIntervalFromScaled (477423082483326843/1000000000000000000:ℚ) (3406308404735,3411539610683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093)⟩,⟨powerIntervalFromScaled (97297239793023787/125000000000000000:ℚ) (6942338843705,6945949901270), powerIntervalFromScaled (827007524344026843/1000000000000000000:ℚ) (7583026052610,7586016121489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (122612440636565771/250000000000000000:ℚ) (3542529630234,3547771805136), powerIntervalFromScaled (133103910982438597/250000000000000000:ℚ) (3992557474536,3997784288434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (585558551567/411159552000:ℚ) (21691834217743,21768669012486), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21888214303716,21966648666473)⟩,⟨powerIntervalFromScaled (110227307733865771/250000000000000000:ℚ) (3033552824248,3038713343392), powerIntervalFromScaled (120938525356488597/250000000000000000:ℚ) (3472303320436,3477540791182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (196889027378015771/250000000000000000:ℚ) (7061898342293,7065399681625), powerIntervalFromScaled (209162433749638597/250000000000000000:ℚ) (7712150466372,7715005831453)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (495026419928581173/1000000000000000000:ℚ) (3590784000683,3596028255623), powerIntervalFromScaled (67171881555721549/125000000000000000:ℚ) (4046844731956,4052064636390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21888214303716,21966648666473), powerIntervalFromScaled (590387947441/411159552000:ℚ) (22085556471049,22165606408885)⟩,⟨powerIntervalFromScaled (446761440192481173/1000000000000000000:ℚ) (3092380234869,3097556054100), powerIntervalFromScaled (61251467528984049/125000000000000000:ℚ) (3537922047009,3543163974511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (796677243046781173/1000000000000000000:ℚ) (7181346591840,7184735437329), powerIntervalFromScaled (105779447030309049/125000000000000000:ℚ) (7841195364925,7843913034549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (499515176466643383/1000000000000000000:ℚ) (3638309886913,3643555287191), powerIntervalFromScaled (21689864788961781/40000000000000000:ℚ) (4100393661903,4105605734279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (22085556471049,22165606408885), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22283861469207,22365543041775)⟩,⟨powerIntervalFromScaled (452539689932343383/1000000000000000000:ℚ) (3150810470073,3155999907048), powerIntervalFromScaled (19847828808445781/40000000000000000:ℚ) (3603145398245,3608390036857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (805741072942843383/1000000000000000000:ℚ) (7300664628431,7303938278880), powerIntervalFromScaled (34230591354817781/40000000000000000:ℚ) (7970141165314,7972718225700)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739)⟩,⟨powerIntervalFromScaled (503915758847325761/1000000000000000000:ℚ) (3685091907605,3690337571259), powerIntervalFromScaled (547030052406814823/1000000000000000000:ℚ) (4153188000434,4158391375679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22283861469207,22365543041775), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22483130045175,22566459364573)⟩,⟨powerIntervalFromScaled (458243723161825761/1000000000000000000:ℚ) (3208825347590,3214026777468), powerIntervalFromScaled (502305765390214823/1000000000000000000:ℚ) (3667954545627,3673200211591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (814747355682225761/1000000000000000000:ℚ) (7419833741875,7422989570163), powerIntervalFromScaled (865237096344814823/1000000000000000000:ℚ) (8098968533848,8101402148772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (63528487039049653/125000000000000000:ℚ) (3731115010892,3736360107808), powerIntervalFromScaled (275862529936725439/500000000000000000:ℚ) (4205211806566,4210405676261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22483130045175,22566459364573), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22683362943476,22768356174109)⟩,⟨powerIntervalFromScaled (57984160671512153/125000000000000000:ℚ) (3266407045321,3271618900240), powerIntervalFromScaled (254170801229475439/500000000000000000:ℚ) (3732331008804,3737576079733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (102961981273137153/125000000000000000:ℚ) (7538835469580,7541870922311), powerIntervalFromScaled (437326127371325439/500000000000000000:ℚ) (8227658380235,8229945790702)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (603896910023/411159552000:ℚ) (23207363619430,23296749567800)⟩,⟨powerIntervalFromScaled (6496337008572319/12500000000000000:ℚ) (3854498754194,3859738367665), powerIntervalFromScaled (546854491036004101/1000000000000000000:ℚ) (4151246604521,4156450316592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22683362943476,22768356174109), powerIntervalFromScaled (399226260147/274106368000:ℚ) (22783841245497,22869672509707)⟩,⟨powerIntervalFromScaled (5958547057081069/12500000000000000:ℚ) (3398627635150,3403857994272), powerIntervalFromScaled (504146785226704101/1000000000000000000:ℚ) (3687553090999,3692798744982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (320431391017/205579776000:ℚ) (26432163972822,26549739636643)⟩,⟨powerIntervalFromScaled (10498024472972319/12500000000000000:ℚ) (7755049694676,7757859623293), powerIntervalFromScaled (872153497920304101/1000000000000000000:ℚ) (8193442486844,8195769051420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (23207363619430,23296749567800), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325)⟩,⟨powerIntervalFromScaled (52182819208618843/100000000000000000:ℚ) (3877436366648,3882674334914), powerIntervalFromScaled (109820658512137787/200000000000000000:ℚ) (4176135848054,4181335144129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399226260147/274106368000:ℚ) (22783841245497,22869672509707), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22884560906192,22971234264632)⟩,⟨powerIntervalFromScaled (47947595469288843/100000000000000000:ℚ) (3427664155783,3432897586723), powerIntervalFromScaled (101414979818277787/200000000000000000:ℚ) (3718791630116,3724036958499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (26432163972822,26549739636643), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (84430822742538843/100000000000000000:ℚ) (7815195451359,7817941108593), powerIntervalFromScaled (175356388215297787/200000000000000000:ℚ) (8256855788289,8259109627251)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325), powerIntervalFromScaled (606127698149/411159552000:ℚ) (23395520090675,23486496720276)⟩,⟨powerIntervalFromScaled (32745449122187559/62500000000000000:ℚ) (3900175465083,3905411611548), powerIntervalFromScaled (22053192051167907/40000000000000000:ℚ) (4200824257310,4206018964240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22884560906192,22971234264632), powerIntervalFromScaled (240501635263/164463820800:ℚ) (22985522017943,23073041537764)⟩,⟨powerIntervalFromScaled (30140588177668809/62500000000000000:ℚ) (3456582396368,3461818538217), powerIntervalFromScaled (20399371321119907/40000000000000000:ℚ) (3749912037932,3755156670153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26667451722277,26787157957197)⟩,⟨powerIntervalFromScaled (53047496379737559/62500000000000000:ℚ) (7875289947547,7877970730155), powerIntervalFromScaled (35255836998851907/40000000000000000:ℚ) (8320223310469,8322403783903)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (23395520090675,23486496720276), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (65750488660544023/125000000000000000:ℚ) (3922714275239,3927948429542), powerIntervalFromScaled (110706796388740517/200000000000000000:ℚ) (4225309969786,4230499921077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (240501635263/164463820800:ℚ) (22985522017943,23073041537764), powerIntervalFromScaled (100410239521/68526592000:ℚ) (23086724672980,23175094427826)⟩,⟨powerIntervalFromScaled (60625512751394023/125000000000000000:ℚ) (3485380250303,3490618749154), powerIntervalFromScaled (102574980785520517/200000000000000000:ℚ) (3780912135984,3786155708862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26667451722277,26787157957197), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (106649634055569023/125000000000000000:ℚ) (7935330957930,7937946271808), powerIntervalFromScaled (177199083655500517/200000000000000000:ℚ) (8383542760687,8385649238144)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23584502432685,23677083739675)⟩,⟨powerIntervalFromScaled (528058329216267097/1000000000000000000:ℚ) (3945051042202,3950283040160), powerIntervalFromScaled (555715799464731581/1000000000000000000:ℚ) (4249591142189,4254776177941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (23086724672980,23175094427826), powerIntervalFromScaled (1207337572189/822319104000:ℚ) (23188168963385,23277393033380)⟩,⟨powerIntervalFromScaled (487739997338967097/1000000000000000000:ℚ) (3514055631233,3519296140143), powerIntervalFromScaled (515746728835231581/1000000000000000000:ℚ) (3811789765779,3817031923473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218)⟩,⟨powerIntervalFromScaled (857619589329667097/1000000000000000000:ℚ) (7995316271327,7997865531491), powerIntervalFromScaled (890580389819031581/1000000000000000000:ℚ) (8446811860274,8448843720751)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23584502432685,23677083739675), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449)⟩,⟨powerIntervalFromScaled (530090413040736613/1000000000000000000:ℚ) (3967184030264,3972413713813), powerIntervalFromScaled (557875218910263927/1000000000000000000:ℚ) (4273665950314,4278845917165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1207337572189/822319104000:ℚ) (23188168963385,23277393033380), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23289854981089,23379937452833)⟩,⟨powerIntervalFromScaled (490457066110736613/1000000000000000000:ℚ) (3542606472803,3547848651759), powerIntervalFromScaled (518599724948663927/1000000000000000000:ℚ) (3842542788553,3847783182535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (862027463670236613/1000000000000000000:ℚ) (8055243690536,8057726321096), powerIntervalFromScaled (895150808569663927/1000000000000000000:ℚ) (8510028344448,8511984976360)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23774311222112,23868511243299)⟩,⟨powerIntervalFromScaled (133025032048600681/250000000000000000:ℚ) (3989111522801,3994338739940), powerIntervalFromScaled (112002441100700509/200000000000000000:ℚ) (4297532588907,4302707339977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23289854981089,23379937452833), powerIntervalFromScaled (404055656021/274106368000:ℚ) (23391782817876,23482727784431)⟩,⟨powerIntervalFromScaled (123288819438400681/250000000000000000:ℚ) (3571030728422,3576274244302), powerIntervalFromScaled (104286771923340509/200000000000000000:ℚ) (3873169085052,3878407374062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776)⟩,⟨powerIntervalFromScaled (216605166636325681/250000000000000000:ℚ) (8115111032180,8117526466317), powerIntervalFromScaled (179941328730240509/200000000000000000:ℚ) (8573189962150,8575070763313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23774311222112,23868511243299), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (534087442259341411/1000000000000000000:ℚ) (4010831822148,4016056426878), powerIntervalFromScaled (562126724622169711/1000000000000000000:ℚ) (4321189271555,4326358666384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404055656021/274106368000:ℚ) (23391782817876,23482727784431), powerIntervalFromScaled (607290833/411159552:ℚ) (23493952565380,23585764126266)⟩,⟨powerIntervalFromScaled (495834601835741411/1000000000000000000:ℚ) (3599326371037,3604570897575), powerIntervalFromScaled (524249100338069711/1000000000000000000:ℚ) (3903666555309,3908902405322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (870799169171841411/1000000000000000000:ℚ) (8174916126554,8177263806498), powerIntervalFromScaled (904247864332469711/1000000000000000000:ℚ) (8636294475914,8638098853519)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23964947033898,24060779846640)⟩,⟨powerIntervalFromScaled (536052322961473261/1000000000000000000:ℚ) (4032343249475,4037565101740), powerIntervalFromScaled (282109370898170529/500000000000000000:ℚ) (4344634230557,4349798135052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23493952565380,23585764126266), powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23596364315088,23689046576273)⟩,⟨powerIntervalFromScaled (498495008065273261/1000000000000000000:ℚ) (3627491392911,3632736610656), powerIntervalFromScaled (263522707379820529/500000000000000000:ℚ) (3934033118428,3939266202617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952)⟩,⟨powerIntervalFromScaled (875162942904373261/1000000000000000000:ℚ) (8234656817493,8236936194497), powerIntervalFromScaled (454387220013770529/500000000000000000:ℚ) (8699339661717,8701067032308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23964947033898,24060779846640), powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554)⟩,⟨powerIntervalFromScaled (134498684542467983/250000000000000000:ℚ) (4053644144677,4058863110308), powerIntervalFromScaled (283144111353858943/500000000000000000:ℚ) (4367865716822,4373024003193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23596364315088,23689046576273), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23699018158340,23792575232231)⟩,⟨powerIntervalFromScaled (125284116572217983/250000000000000000:ℚ) (3655523805407,3660769401686), powerIntervalFromScaled (264911385337708943/500000000000000000:ℚ) (3964266712379,3969496711075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (219877989808267983/250000000000000000:ℚ) (8294330962222,8296541496538), powerIntervalFromScaled (456643170147308943/500000000000000000:ℚ) (8762323308842,8763973098295)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554), powerIntervalFromScaled (615050850653/411159552000:ℚ) (24156410441288,24253890163395)⟩,⟨powerIntervalFromScaled (21596586235780437/40000000000000000:ℚ) (4074732866254,4079948816906), powerIntervalFromScaled (113667026637652233/200000000000000000:ℚ) (4390881999751,4396034546455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23699018158340,23792575232231), powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23801914186329,23896350191766)⟩,⟨powerIntervalFromScaled (20150357859616437/40000000000000000:ℚ) (3683421638778,3688667307659), powerIntervalFromScaled (106516227205072233/200000000000000000:ℚ) (3994365293800,3999591894456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862)⟩,⟨powerIntervalFromScaled (35353847591296437/40000000000000000:ℚ) (8353936431214,8356077592071), powerIntervalFromScaled (183556706966992233/200000000000000000:ℚ) (8825243219751,8826814863249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (24156410441288,24253890163395), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (541812044286074201/1000000000000000000:ℚ) (4095607791208,4100820604302), powerIntervalFromScaled (570359439217887231/1000000000000000000:ℚ) (4413681367125,4418828058805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23801914186329,23896350191766), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23905052490102,24000371552345)⟩,⟨powerIntervalFromScaled (506362418790174201/1000000000000000000:ℚ) (3711182941965,3716428384219), powerIntervalFromScaled (535320478892987231/1000000000000000000:ℚ) (4024326837784,4029549734936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (888165606310774201/1000000000000000000:ℚ) (8413471108070,8415542373648), powerIntervalFromScaled (922265993490787231/1000000000000000000:ℚ) (8888097209937,8889590151946)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (617281638779/411159552000:ℚ) (24348702015836,24447842805475)⟩,⟨powerIntervalFromScaled (54368687163361357/100000000000000000:ℚ) (4116267314927,4121476873590), powerIntervalFromScaled (143090276731147793/250000000000000000:ℚ) (4436262125012,4441402852439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23905052490102,24000371552345), powerIntervalFromScaled (81777010379/54821273600:ℚ) (24008433160561,24104639411286)⟩,⟨powerIntervalFromScaled (50894685344281357/100000000000000000:ℚ) (3738805782396,3744050705453), powerIntervalFromScaled (134510191876422793/250000000000000000:ℚ) (4054149337710,4059368232939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677)⟩,⟨powerIntervalFromScaled (89247018070801357/100000000000000000:ℚ) (8472932889370,8474933746776), powerIntervalFromScaled (231683421561197793/250000000000000000:ℚ) (8950883107811,8952296802059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (617281638779/411159552000:ℚ) (24348702015836,24447842805475), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249)⟩,⟨powerIntervalFromScaled (109107821272899523/200000000000000000:ℚ) (4136709851094,4141916044098), powerIntervalFromScaled (114868020516385951/200000000000000000:ℚ) (4458622597655,4463757257667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81777010379/54821273600:ℚ) (24008433160561,24104639411286), powerIntervalFromScaled (614534926811/411159552000:ℚ) (24112056288460,24209153865751)⟩,⟨powerIntervalFromScaled (102302444167399523/200000000000000000:ℚ) (3766288245796,3771532363713), powerIntervalFromScaled (108148394046425951/200000000000000000:ℚ) (4083830805040,4089045406932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (179351976999079523/200000000000000000:ℚ) (8532319684557,8534249629798), powerIntervalFromScaled (186237316643705951/200000000000000000:ℚ) (9013598754565,9014932664018)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249), powerIntervalFromScaled (7288381493/4837171200:ℚ) (24541822327422,24642638383020)⟩,⟨powerIntervalFromScaled (547368717041894619/1000000000000000000:ℚ) (4156933831571,4162136553275), powerIntervalFromScaled (72037049076061717/125000000000000000:ℚ) (4480761127380,4485889622821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (24112056288460,24209153865751), powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24215921964413,24313915012748)⟩,⟨powerIntervalFromScaled (514058491493194619/1000000000000000000:ℚ) (3793628435994,3798871469408), powerIntervalFromScaled (67928006947661717/125000000000000000:ℚ) (4113369269140,4118579293248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643)⟩,⟨powerIntervalFromScaled (901034691323494619/1000000000000000000:ℚ) (8591629415799,8593487953761), powerIntervalFromScaled (116953081833849217/125000000000000000:ℚ) (9076242004047,9077495600883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (7288381493/4837171200:ℚ) (24541822327422,24642638383020), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (549175672364695951/1000000000000000000:ℚ) (4176937706320,4182136856604), powerIntervalFromScaled (57822994356608017/100000000000000000:ℚ) (4502676074496,4507798314158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24215921964413,24313915012748), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24320030278885,24418922949136)⟩,⟨powerIntervalFromScaled (516585636063795951/1000000000000000000:ℚ) (3820824474752,3826066150844), powerIntervalFromScaled (54608699220188017/100000000000000000:ℚ) (4142762777115,4147967945918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (905294571971695951/1000000000000000000:ℚ) (8650860017872,8652646662295), powerIntervalFromScaled (94004787099728017/100000000000000000:ℚ) (9138810722651,9139983488238)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (621743215031/411159552000:ℚ) (24735771944259,24838277504407)⟩,⟨powerIntervalFromScaled (275479970582755881/500000000000000000:ℚ) (4196719943289,4201915427499), powerIntervalFromScaled (145035180539700219/250000000000000000:ℚ) (4524365817203,4529481715764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24320030278885,24418922949136), powerIntervalFromScaled (72724349849/48371712000:ℚ) (24424381322203,24524177771619)⟩,⟨powerIntervalFromScaled (259546812665205881/500000000000000000:ℚ) (3847874501571,3853114554026), powerIntervalFromScaled (137182687220000219/250000000000000000:ℚ) (4172009393621,4177209436484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103)⟩,⟨powerIntervalFromScaled (454769749673105881/500000000000000000:ℚ) (8710009438031,8711723711480), powerIntervalFromScaled (236114050682100219/250000000000000000:ℚ) (9201302789182,9202394214055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (621743215031/411159552000:ℚ) (24735771944259,24838277504407), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680)⟩,⟨powerIntervalFromScaled (552721492410119909/1000000000000000000:ℚ) (4216279028340,4221470757221), powerIntervalFromScaled (116405739046336057/200000000000000000:ℚ) (4545828751506,4550938229468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72724349849/48371712000:ℚ) (24424381322203,24524177771619), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24528975184545,24629679576751)⟩,⟨powerIntervalFromScaled (521582430204519909/1000000000000000000:ℚ) (3874776673538,3880014842502), powerIntervalFromScaled (110271058907756057/200000000000000000:ℚ) (4201107200708,4206301853844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (913769445980219909/1000000000000000000:ℚ) (8769075635906,8770717069748), powerIntervalFromScaled (189769924105716057/200000000000000000:ℚ) (9263716094750,9264725678585)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680), powerIntervalFromScaled (623974003157/411159552000:ℚ) (24930551432905,25034760776263)⟩,⟨powerIntervalFromScaled (34653768449738959/62500000000000000:ℚ) (4235613465143,4240801354782), powerIntervalFromScaled (116778765953872781/200000000000000000:ℚ) (4567063291121,4572166274751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24528975184545,24629679576751), powerIntervalFromScaled (413714447769/274106368000:ℚ) (24633811955951,24735428460936)⟩,⟨powerIntervalFromScaled (32753251357763959/62500000000000000:ℚ) (3901529165135,3906765197176), powerIntervalFromScaled (110792119647332781/200000000000000000:ℚ) (4230054297655,4235243304083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517)⟩,⟨powerIntervalFromScaled (57374024033201459/62500000000000000:ℚ) (8828056583364,8829624717745), powerIntervalFromScaled (190645619038952781/200000000000000000:ℚ) (9326048542650,9326975794241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (623974003157/411159552000:ℚ) (24930551432905,25034760776263), powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713)⟩,⟨powerIntervalFromScaled (17380509960953893/31250000000000000:ℚ) (4254721775103,4259905746865), powerIntervalFromScaled (585736092895241707/1000000000000000000:ℚ) (4588067867399,4593164288663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (413714447769/274106368000:ℚ) (24633811955951,24735428460936), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24738891726317,24841424520427)⟩,⟨powerIntervalFromScaled (16453199095472643/31250000000000000:ℚ) (3928130168097,3933363816164), powerIntervalFromScaled (556546629166641707/1000000000000000000:ℚ) (4258848800811,4264031910314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28818258993160143/31250000000000000:ℚ) (8886950264414,8888444648230), powerIntervalFromScaled (957591597655641707/1000000000000000000:ℚ) (9388298048256,9389142485488)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713), powerIntervalFromScaled (626204791283/411159552000:ℚ) (25126161358275,25232088803478)⟩,⟨powerIntervalFromScaled (557869532431921367/1000000000000000000:ℚ) (4273602497272,4278782477737), powerIntervalFromScaled (587555451869643821/1000000000000000000:ℚ) (4608840929234,4613930725740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24738891726317,24841424520427), powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24844214585397,24947667851327)⟩,⟨powerIntervalFromScaled (528933449487921367/1000000000000000000:ℚ) (3954577891240,3959808914620), powerIntervalFromScaled (559113356654543821/1000000000000000000:ℚ) (4287488843439,4292665812527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483)⟩,⟨powerIntervalFromScaled (926369128634721367/1000000000000000000:ℚ) (8945754675084,8947174865957), powerIntervalFromScaled (961940098970143821/1000000000000000000:ℚ) (9450462538904,9451223688733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (626204791283/411159552000:ℚ) (25126161358275,25232088803478), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900)⟩,⟨powerIntervalFromScaled (559539905725391811/1000000000000000000:ℚ) (4292254188264,4297430109167), powerIntervalFromScaled (589351874089576691/1000000000000000000:ℚ) (4629380942996,4634464057929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24844214585397,24947667851327), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24949780622805,25054158549590)⟩,⟨powerIntervalFromScaled (531345228437591811/1000000000000000000:ℚ) (3980870560307,3986098724585), powerIntervalFromScaled (561660750158576691/1000000000000000000:ℚ) (4315972575572,4321143167435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (930538880118191811/1000000000000000000:ℚ) (9004467823311,9005813387563), powerIntervalFromScaled (966273570326476691/1000000000000000000:ℚ) (9512539953791,9513217352215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900), powerIntervalFromScaled (628435579409/411159552000:ℚ) (25322602283649,25430262189212)⟩,⟨powerIntervalFromScaled (280593704122096091/500000000000000000:ℚ) (4310675422187,4315847220353), powerIntervalFromScaled (36945332942892529/62500000000000000:ℚ) (4649686392437,4654762774499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24949780622805,25054158549590), powerIntervalFromScaled (250160427011/164463820800:ℚ) (25055589928015,25160896711021)⟩,⟨powerIntervalFromScaled (266868839721346091/500000000000000000:ℚ) (4007006417822,4012231494836), powerIntervalFromScaled (35261798704198779/62500000000000000:ℚ) (4344298163855,4349462148326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755)⟩,⟨powerIntervalFromScaled (467346757689296091/500000000000000000:ℚ) (9063087728840,9064358241468), powerIntervalFromScaled (60661998940036279/62500000000000000:ℚ) (9574528243863,9575121435900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (628435579409/411159552000:ℚ) (25322602283649,25430262189212), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (562812009727290937/1000000000000000000:ℚ) (4328864790558,4334032407841), powerIntervalFromScaled (59287577852562899/100000000000000000:ℚ) (4669755778639,4674825381984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250160427011/164463820800:ℚ) (25055589928015,25160896711021), powerIntervalFromScaled (39163026031/25697472000:ℚ) (25161642590358,25267882431279)⟩,⟨powerIntervalFromScaled (536110774163890937/1000000000000000000:ℚ) (4032983722939,4038205490742), powerIntervalFromScaled (56669741369932899/100000000000000000:ℚ) (4372463791419,4377620944930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (938833007682790937/1000000000000000000:ℚ) (9121612423116,9122807467764), powerIntervalFromScaled (97489530855592899/100000000000000000:ℚ) (9636425371722,9636933911382)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (126133273507/82231910400:ℚ) (25519874770685,25629281534910)⟩,⟨powerIntervalFromScaled (564413680038979333/1000000000000000000:ℚ) (4346820902238,4351984285455), powerIntervalFromScaled (594603196205461673/1000000000000000000:ℚ) (4689587619919,4694650404091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (25161642590358,25267882431279), powerIntervalFromScaled (418543843643/274106368000:ℚ) (25267938699030,25375115805873)⟩,⟨powerIntervalFromScaled (538464484382879333/1000000000000000000:ℚ) (4058800751298,4064018994113), powerIntervalFromScaled (569186623301761673/1000000000000000000:ℚ) (4400467657723,4405617763264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268)⟩,⟨powerIntervalFromScaled (942957330415879333/1000000000000000000:ℚ) (9180039949173,9181159118109), powerIntervalFromScaled (979183518441261673/1000000000000000000:ℚ) (9698229311511,9698652761775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (126133273507/82231910400:ℚ) (25519874770685,25629281534910), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25618823024902,25729108630231)⟩,⟨powerIntervalFromScaled (70749048645928871/125000000000000000:ℚ) (4364542383356,4369701484228), powerIntervalFromScaled (149076887013886291/250000000000000000:ℚ) (4709180451776,4714236381645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (418543843643/274106368000:ℚ) (25267938699030,25375115805873), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25374478343083,25482596930164)⟩,⟨powerIntervalFromScaled (67599847750241371/125000000000000000:ℚ) (4084455794892,4089670303069), powerIntervalFromScaled (142914094512211291/250000000000000000:ℚ) (4428307978431,4433450825507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (118383307135103871/125000000000000000:ℚ) (9238368361548,9239411255635), powerIntervalFromScaled (245864146097511291/250000000000000000:ℚ) (9759938048820,9760275981611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25618823024902,25729108630231), powerIntervalFromScaled (632897155661/411159552000:ℚ) (25717979379427,25829147440312)⟩,⟨powerIntervalFromScaled (567548107223774091/1000000000000000000:ℚ) (4382027877243,4387182652327), powerIntervalFromScaled (298994401068016451/500000000000000000:ℚ) (4728532826818,4733581872517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25374478343083,25482596930164), powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25481261611434,25590325899371)⟩,⟨powerIntervalFromScaled (543113639041874091/1000000000000000000:ℚ) (4109947161921,4115157731896), powerIntervalFromScaled (287053324020966451/500000000000000000:ℚ) (4455982985283,4461118369873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151)⟩,⟨powerIntervalFromScaled (951160361296874091/1000000000000000000:ℚ) (9296595726166,9297561954837), powerIntervalFromScaled (493857239109966451/500000000000000000:ℚ) (9821549580599,9821801576761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (632897155661/411159552000:ℚ) (25717979379427,25829147440312), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856)⟩,⟨powerIntervalFromScaled (569080804441502219/1000000000000000000:ℚ) (4399276044370,4404426454998), powerIntervalFromScaled (299823463318255943/500000000000000000:ℚ) (4747643314695,4752685451559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25481261611434,25590325899371), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25588288592860,25698302808562)⟩,⟨powerIntervalFromScaled (545409027642202219/1000000000000000000:ℚ) (4135273176674,4140479610922), powerIntervalFromScaled (288268701753555943/500000000000000000:ℚ) (4483490925956,4488618650466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (955239016799002219/1000000000000000000:ℚ) (9354720120254,9355609301486), powerIntervalFromScaled (495978585935355943/500000000000000000:ℚ) (9883061915049,9883227564314)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856), powerIntervalFromScaled (12724866757/8223191040:ℚ) (26016697741898,26130534905618)⟩,⟨powerIntervalFromScaled (562119741466181761/1000000000000000000:ℚ) (4321111078868,4326280491706), powerIntervalFromScaled (611349330090249447/1000000000000000000:ℚ) (4883202230929,4888192240597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25588288592860,25698302808562), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25803074049360,25915000826449)⟩,⟨powerIntervalFromScaled (539214210350781761/1000000000000000000:ℚ) (4067035072229,4072252141470), powerIntervalFromScaled (589795922173349447/1000000000000000000:ℚ) (4634462531691,4639543973554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (950831687728481761/1000000000000000000:ℚ) (9291916788231,9292889196674), powerIntervalFromScaled (1008852516795749447/1000000000000000000:ℚ) (10129022529747,10129207821561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (26016697741898,26130534905618), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (56498184856721549/100000000000000000:ℚ) (4353196159891,4358358014377), powerIntervalFromScaled (307296028350994107/500000000000000000:ℚ) (4920976605768,4925951128475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25803074049360,25915000826449), powerIntervalFromScaled (159066802061/102789888000:ℚ) (26018835420059,26132691741483)⟩,⟨powerIntervalFromScaled (54361947931341549/100000000000000000:ℚ) (4115524125692,4120733803993), powerIntervalFromScaled (297304624273144107/500000000000000000:ℚ) (4689657150902,4694719910955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (95882460344911549/100000000000000000:ℚ) (9405911555834,9406732453955), powerIntervalFromScaled (508659973659394107/500000000000000000:ℚ) (10252915075638,10253280502744)⟩⟩])

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (320352457051/205579776000:ℚ) (26417906516640,26535353385975)⟩,⟨powerIntervalFromScaled (567751256524517269/1000000000000000000:ℚ) (4384312791166,4389466993627), powerIntervalFromScaled (617741790909765943/1000000000000000000:ℚ) (4957754954096,4962714001361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (26018835420059,26132691741483), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26235573410255,26351376309015)⟩,⟨powerIntervalFromScaled (547946289069117269/1000000000000000000:ℚ) (4163324561295,4168526156897), powerIntervalFromScaled (599344083213765943/1000000000000000000:ℚ) (4744151130828,4749194538384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (966755964292117269/1000000000000000000:ℚ) (9519458173039,9520126202014), powerIntervalFromScaled (1025726177640065943/1000000000000000000:ℚ) (10376376702397,10376923766545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (26417906516640,26535353385975), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621)⟩,⟨powerIntervalFromScaled (570427733426078687/1000000000000000000:ℚ) (4414451196819,4419597687868), powerIntervalFromScaled (620798283684395739/1000000000000000000:ℚ) (4993526515708,4998470138347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26235573410255,26351376309015), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26453288723077,26571055282106)⟩,⟨powerIntervalFromScaled (552194422787578687/1000000000000000000:ℚ) (4210423811707,4215616678369), powerIntervalFromScaled (604000193232895739/1000000000000000000:ℚ) (4797931109961,4802954544371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (974625566080378687/1000000000000000000:ℚ) (9632541843621,9633055711184), powerIntervalFromScaled (1034070988386095739/1000000000000000000:ℚ) (10499392010456,10500122142991)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621), powerIntervalFromScaled (322583245177/205579776000:ℚ) (26822453778733,26943568815527)⟩,⟨powerIntervalFromScaled (573011049185870353/1000000000000000000:ℚ) (4443601870251,4448740623732), powerIntervalFromScaled (311880643974965417/500000000000000000:ℚ) (5028280794735,5033209081815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26453288723077,26571055282106), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26671982059509,26791729411544)⟩,⟨powerIntervalFromScaled (556363665404070353/1000000000000000000:ℚ) (4256809554355,4261993090630), powerIntervalFromScaled (304288673775815417/500000000000000000:ℚ) (4850983966577,4855986856525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346)⟩,⟨powerIntervalFromScaled (982433206362670353/1000000000000000000:ℚ) (9745147941874,9745506421875), powerIntervalFromScaled (521177081015915417/500000000000000000:ℚ) (10621945768883,10622860331163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (26822453778733,26943568815527), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (575500975514358111/1000000000000000000:ℚ) (4471755572673,4476886594594), powerIntervalFromScaled (313315279276638249/500000000000000000:ℚ) (5062007558157,5066920635946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26671982059509,26791729411544), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26891654118395,27013399445856)⟩,⟨powerIntervalFromScaled (560453803591958111/1000000000000000000:ℚ) (4302469708063,4307643356576), powerIntervalFromScaled (306537658489138249/500000000000000000:ℚ) (4903296815523,4908278638303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (990178684385458111/1000000000000000000:ℚ) (9857262009978,9857463941946), powerIntervalFromScaled (525287741435338249/500000000000000000:ℚ) (10744022912834,10745123196655)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (324814033303/205579776000:ℚ) (27230343932861,27355185912142)⟩,⟨powerIntervalFromScaled (577897285889993717/1000000000000000000:ℚ) (4498903331765,4504026659231), powerIntervalFromScaled (157351463058244103/250000000000000000:ℚ) (5094696834424,5099594865327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26891654118395,27013399445856), powerIntervalFromScaled (648340697929/411159552000:ℚ) (27112305596463,27236066131328)⟩,⟨powerIntervalFromScaled (564464625733093717/1000000000000000000:ℚ) (4347392429850,4352555676563), powerIntervalFromScaled (154373468537894103/250000000000000000:ℚ) (4954857005158,4959817285951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657)⟩,⟨powerIntervalFromScaled (997861801064493717/1000000000000000000:ℚ) (9968869755456,9968914044158), powerIntervalFromScaled (264683684246119103/250000000000000000:ℚ) (10865608541080,10866895769103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (27230343932861,27355185912142), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805)⟩,⟨powerIntervalFromScaled (29009987776585491/50000000000000000:ℚ) (4525036440469,4530152140606), powerIntervalFromScaled (632086927589250117/1000000000000000000:ℚ) (5126338912183,5131222093679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (27112305596463,27236066131328), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27333937188329,27459730212014)⟩,⟨powerIntervalFromScaled (28419796094595491/50000000000000000:ℚ) (4391566111923,4396718485392), powerIntervalFromScaled (621832793510150117/1000000000000000000:ℚ) (5005652114428,5010590425574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (50274117947920491/50000000000000000:ℚ) (10079842663735,10079957048749), powerIntervalFromScaled (1066831712213650117/1000000000000000000:ℚ) (10986687913624,10988163239804)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805), powerIntervalFromScaled (327044821429/205579776000:ℚ) (27641581359108,27770209367658)⟩,⟨powerIntervalFromScaled (14560204034263139/25000000000000000:ℚ) (4550146455883,4555254624750), powerIntervalFromScaled (634673545055034767/1000000000000000000:ℚ) (5156924339138,5161792902698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27333937188329,27459730212014), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27556549586521,27684392429757)⟩,⟨powerIntervalFromScaled (14306187094668139/25000000000000000:ℚ) (4434979378783,4440120449416), powerIntervalFromScaled (626091851264934767/1000000000000000000:ℚ) (5055669950125,5060585910381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403)⟩,⟨powerIntervalFromScaled (25326004056028139/25000000000000000:ℚ) (10190235896005,10190509920831), powerIntervalFromScaled (1074866198129534767/1000000000000000000:ℚ) (11107246449420,11108910959439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (327044821429/205579776000:ℚ) (27641581359108,27770209367658), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165)⟩,⟨powerIntervalFromScaled (146130570506058271/250000000000000000:ℚ) (4574225198300,4579325959796), powerIntervalFromScaled (318582733433563441/500000000000000000:ℚ) (5186443920998,5191298131005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27556549586521,27684392429757), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27780143481486,27910053524201)⟩,⟨powerIntervalFromScaled (144004776191383271/250000000000000000:ℚ) (4477621084540,4482750463840), powerIntervalFromScaled (315135412685363441/500000000000000000:ℚ) (5104898544260,5109791818062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (255133754169233271/250000000000000000:ℚ) (10300079994127,10300514560977), powerIntervalFromScaled (541418993003213441/500000000000000000:ℚ) (11227269724158,11229124435864)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165), powerIntervalFromScaled (165195501809/102789888000:ℚ) (28264723155405,28399141674078)⟩,⟨powerIntervalFromScaled (283847707667325261/500000000000000000:ℚ) (4383684682326,4388839042367), powerIntervalFromScaled (660612239625675177/1000000000000000000:ℚ) (5466765673770,5471471842661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27780143481486,27910053524201), powerIntervalFromScaled (110069031269/68526592000:ℚ) (28230278513222,28364375290857)⟩,⟨powerIntervalFromScaled (280432048671675261/500000000000000000:ℚ) (4307058433195,4312231049719), powerIntervalFromScaled (657135601303575177/1000000000000000000:ℚ) (5424908751804,5429638352166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (504560123579525261/500000000000000000:ℚ) (10132932657725,10133123601769), powerIntervalFromScaled (1117340599386875177/1000000000000000000:ℚ) (11751359583380,11754066058891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (28264723155405,28399141674078), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (285546157770137231/500000000000000000:ℚ) (4421944732602,4427089260728), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (28230278513222,28364375290857), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (283823925660987231/500000000000000000:ℚ) (4383149698481,4388304192637), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (511717769804387231/500000000000000000:ℚ) (10342688527227,10343185819938), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T20Pack4Fast.wy smallRowParametersB9T20Pack4Fast.wz smallRowParametersB9T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6231047273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5448423273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-8933/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6953753273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4599449273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-32213/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
