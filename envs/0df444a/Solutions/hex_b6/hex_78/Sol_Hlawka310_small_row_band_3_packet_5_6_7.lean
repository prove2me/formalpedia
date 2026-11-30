-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_5_6_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:16:58.381458+00:00
-- url     : https://prove2.me/submissions/a11c0105-b3eb-4c7a-afde-09b769dd58a7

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

def smallRowParametersB3T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6122603273129/8000000000000:ℚ),(4392875273129/8000000000000:ℚ),(90681/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (747574441/6424368000:ℚ) (100199010783,102377658770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (89011619216850311/200000000000000000:ℚ) (3043365592275,3048775506592), powerIntervalFromScaled (871269851092812221/1000000000000000000:ℚ) (8166864607819,8169333988123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (100199010783,102377658770), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (82312995332770311/200000000000000000:ℚ) (2712836244532,2718125111634), powerIntervalFromScaled (861820029857012221/1000000000000000000:ℚ) (8037032612843,8039655079071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (64763442039850311/200000000000000000:ℚ) (1907189246060,1911912959514), powerIntervalFromScaled (828427021597912221/1000000000000000000:ℚ) (7583609689656,7586741915774)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247)⟩,⟨powerIntervalFromScaled (30400102781913313/40000000000000000:ℚ) (6681280267878,6685304046933), powerIntervalFromScaled (864722423211089741/1000000000000000000:ℚ) (8076838118444,8079413979813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574)⟩,⟨powerIntervalFromScaled (28970105080605313/40000000000000000:ℚ) (6224590328260,6228997456344), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (24889669604849313/40000000000000000:ℚ) (4979965594863,4985151541440), powerIntervalFromScaled (744085102046689741/1000000000000000000:ℚ) (6476666486216,6480867975096)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622)⟩,⟨powerIntervalFromScaled (400619772377090123/500000000000000000:ℚ) (7220718132001,7224229312603), powerIntervalFromScaled (854704735715535819/1000000000000000000:ℚ) (7939714652086,7942449818623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574), powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447)⟩,⟨powerIntervalFromScaled (382501236435840123/500000000000000000:ℚ) (6745970746633,6749936382615), powerIntervalFromScaled (819132570386235819/1000000000000000000:ℚ) (7458910789137,7462176218660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (327885150885790123/500000000000000000:ℚ) (5379224872772,5384206633740), powerIntervalFromScaled (717427359244935819/1000000000000000000:ℚ) (6138581761305,6143055599552)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1433976183699,1447049312323)⟩,⟨powerIntervalFromScaled (408719358225662803/500000000000000000:ℚ) (7436256472374,7439545769032), powerIntervalFromScaled (845490791798100487/1000000000000000000:ℚ) (7814257170794,7817134997124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1795742782421,1810210043240)⟩,⟨powerIntervalFromScaled (390561321679812803/500000000000000000:ℚ) (6955889391942,6959660027480), powerIntervalFromScaled (809406021229900487/1000000000000000000:ℚ) (7329124161807,7332524926582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1433976183699,1447049312323), powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491)⟩,⟨powerIntervalFromScaled (204509054502608271/250000000000000000:ℚ) (7444245196704,7447526088687), powerIntervalFromScaled (846057819181127763/1000000000000000000:ℚ) (7821959391190,7824828545252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1795742782421,1810210043240), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799)⟩,⟨powerIntervalFromScaled (195438076644908271/250000000000000000:ℚ) (6964130557906,6967893343299), powerIntervalFromScaled (809881159308927763/1000000000000000000:ℚ) (7335447261870,7338841512162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1692005926585,1706111768190)⟩,⟨powerIntervalFromScaled (408740872325178549/500000000000000000:ℚ) (7436831677074,7440120369005), powerIntervalFromScaled (33818968869910557/40000000000000000:ℚ) (7814032127860,7816910207406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074)⟩,⟨powerIntervalFromScaled (390671092230978549/500000000000000000:ℚ) (6958762438510,6962530338973), powerIntervalFromScaled (32372674020226557/40000000000000000:ℚ) (7327937679013,7331339665276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421)⟩,⟨powerIntervalFromScaled (330587319013628549/500000000000000000:ℚ) (5444494809057,5449438894548), powerIntervalFromScaled (27720836322626557/40000000000000000:ℚ) (5834173757125,5838869083679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1692005926585,1706111768190), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154)⟩,⟨powerIntervalFromScaled (407887803030485329/500000000000000000:ℚ) (7414034764811,7417347372838), powerIntervalFromScaled (1687480702439699/2000000000000000:ℚ) (7790495349123,7793399858545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845)⟩,⟨powerIntervalFromScaled (389946783845935329/500000000000000000:ℚ) (6939811973696,6943597881889), powerIntervalFromScaled (1615429110595499/2000000000000000:ℚ) (7306628412620,7310052288020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (328027326083585329/500000000000000000:ℚ) (5382652793152,5387632604712), powerIntervalFromScaled (1375468342040699/2000000000000000:ℚ) (5768889869638,5773629652182)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326)⟩,⟨powerIntervalFromScaled (203229578932167389/250000000000000000:ℚ) (7375906629453,7379259003664), powerIntervalFromScaled (16817135886008439/20000000000000000:ℚ) (7751402191376,7754350364719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614)⟩,⟨powerIntervalFromScaled (194351977199967389/250000000000000000:ℚ) (6907333665315,6911150256498), powerIntervalFromScaled (16101518405904439/20000000000000000:ℚ) (7271579882808,7275039558764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381)⟩,⟨powerIntervalFromScaled (162471253005792389/250000000000000000:ℚ) (5308433036600,5313454324060), powerIntervalFromScaled (13627941817662439/20000000000000000:ℚ) (5690945699622,5695737114687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746)⟩,⟨powerIntervalFromScaled (808910594566967501/1000000000000000000:ℚ) (7322532918452,7325940465309), powerIntervalFromScaled (836824377159539759/1000000000000000000:ℚ) (7696839117246,7699847741268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157)⟩,⟨powerIntervalFromScaled (773886829125867501/1000000000000000000:ℚ) (6861409665502,6865269253126), powerIntervalFromScaled (801402786730239759/1000000000000000000:ℚ) (7222880030815,7226389033038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (642667622441367501/1000000000000000000:ℚ) (5222028051438,5227095672088), powerIntervalFromScaled (674011828389139759/1000000000000000000:ℚ) (5600537805664,5605387112937)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640)⟩,⟨powerIntervalFromScaled (787649484798010653/1000000000000000000:ℚ) (7041465196481,7045153610194), powerIntervalFromScaled (420402793726124833/500000000000000000:ℚ) (7750708534326,7753657479778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183)⟩,⟨powerIntervalFromScaled (753947458543710653/1000000000000000000:ℚ) (6603204308929,6607297016666), powerIntervalFromScaled (402929308010374833/500000000000000000:ℚ) (7281970676527,7285419764958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016)⟩,⟨powerIntervalFromScaled (615299714060410653/1000000000000000000:ℚ) (4898536978684,4903758824194), powerIntervalFromScaled (337371074522524833/500000000000000000:ℚ) (5609457520335,5614301212165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640), powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536)⟩,⟨powerIntervalFromScaled (193181718671839921/250000000000000000:ℚ) (6846302301720,6850175933579), powerIntervalFromScaled (825887174923534721/1000000000000000000:ℚ) (7549468306450,7552637308548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755)⟩,⟨powerIntervalFromScaled (185204147466364921/250000000000000000:ℚ) (6434903132358,6439139718137), powerIntervalFromScaled (792239154884634721/1000000000000000000:ℚ) (7101841883823,7105471352793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (148673519381539921/250000000000000000:ℚ) (4659380456710,4664695930000), powerIntervalFromScaled (653632677408234721/1000000000000000000:ℚ) (5353477587645,5358473886382)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373)⟩,⟨powerIntervalFromScaled (157524358692823941/250000000000000000:ℚ) (5072626991055,5077769671353), powerIntervalFromScaled (209216392879527397/250000000000000000:ℚ) (7697395899754,7700403909821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602)⟩,⟨powerIntervalFromScaled (152542499362098941/250000000000000000:ℚ) (4838642641062,4843889604353), powerIntervalFromScaled (201247156877327397/250000000000000000:ℚ) (7270421308279,7273882163374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338)⟩,⟨powerIntervalFromScaled (108430202968698941/250000000000000000:ℚ) (2930126980452,2935501773678), powerIntervalFromScaled (164710482733977397/250000000000000000:ℚ) (5416291095860,5421251605329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (345324326254062769/500000000000000000:ℚ) (5804850655491,5809566085588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (335351426706762769/500000000000000000:ℚ) (5560180774382,5565055223193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (246965232667212769/500000000000000000:ℚ) (3546883690817,3552376579447)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30000000758678687/40000000000000000:ℚ) (6552463277553,6556600044314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30000000758678687/40000000000000000:ℚ) (6552463277553,6556600044314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4403835669213/5000000000000:ℚ) (8298016481370,8300328094671)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030)⟩,⟨powerIntervalFromScaled (71926331995201073/250000000000000000:ℚ) (1602997467951,1607384672265), powerIntervalFromScaled (856583524838312221/1000000000000000000:ℚ) (7965374584490,7968080207001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038)⟩,⟨powerIntervalFromScaled (30939650803576073/250000000000000000:ℚ) (464038975961,466170955722), powerIntervalFromScaled (627800345539112221/1000000000000000000:ℚ) (5045475370336,5050630992212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (114959526204826073/250000000000000000:ℚ) (3193033887470,3198480602922), powerIntervalFromScaled (1000170238740712221/1000000000000000000:ℚ) (10002497994892,10002501730290)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030), powerIntervalFromScaled (978180511/642436800:ℚ) (24485766780449,24588927962184)⟩,⟨powerIntervalFromScaled (596337892673705591/1000000000000000000:ℚ) (4678318444802,4683627159896), powerIntervalFromScaled (57421951324557899/62500000000000000:ℚ) (8829171686361,8830813239322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174)⟩,⟨powerIntervalFromScaled (369424310275805591/1000000000000000000:ℚ) (2314652429993,2319714674418), powerIntervalFromScaled (40917818474495399/62500000000000000:ℚ) (5366148835270,5371138002436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (738695149105305591/1000000000000000000:ℚ) (6407842697580,6412101808584), powerIntervalFromScaled (65254708859839149/62500000000000000:ℚ) (10653321531877,10654329642782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24485766780449,24588927962184), powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533)⟩,⟨powerIntervalFromScaled (141969172608690311/200000000000000000:ℚ) (6043493027660,6048038525304), powerIntervalFromScaled (1055091710022608923/1000000000000000000:ℚ) (10818660359776,10819933261181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554)⟩,⟨powerIntervalFromScaled (89609643153650311/200000000000000000:ℚ) (3073459203582,3078877383342), powerIntervalFromScaled (753408680524708923/1000000000000000000:ℚ) (6596271401699,6600370163764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (166809295845750311/200000000000000000:ℚ) (7659322786776,7662372640898), powerIntervalFromScaled (1159911206005308923/1000000000000000000:ℚ) (12431678348600,12435724810457)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27939752948110,28074853792623)⟩,⟨powerIntervalFromScaled (110239483338446907/125000000000000000:ℚ) (8313925005304,8316217270523), powerIntervalFromScaled (535254946523803021/500000000000000000:ℚ) (11051420608125,11053072676057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759)⟩,⟨powerIntervalFromScaled (72868200217309407/125000000000000000:ℚ) (4524746379294,4530106558845), powerIntervalFromScaled (374568961830603021/500000000000000000:ℚ) (6541398412747,6545544709574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (123219395660684407/125000000000000000:ℚ) (9791376222211,9791684417758), powerIntervalFromScaled (582115067478953021/500000000000000000:ℚ) (12499657285383,12503827825200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27939752948110,28074853792623), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525)⟩,⟨powerIntervalFromScaled (3678359267130551/3906250000000000:ℚ) (9154567340498,9155774674068), powerIntervalFromScaled (11365687974708551/10000000000000000:ℚ) (12066325641553,12069714861623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083)⟩,⟨powerIntervalFromScaled (2434532837111801/3906250000000000:ℚ) (4991714998430,4996895600319), powerIntervalFromScaled (7949181805266551/10000000000000000:ℚ) (7137160257814,7140754890730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (32327694324097533/31250000000000000:ℚ) (10510065305044,10510847095941), powerIntervalFromScaled (12186219730329551/10000000000000000:ℚ) (13365792290823,13371591217853)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30377110633744,30535985396595)⟩,⟨powerIntervalFromScaled (62595030633441433/62500000000000000:ℚ) (10022317919030,10022351325394), powerIntervalFromScaled (1202786263652688921/1000000000000000000:ℚ) (13111721090159,13117033381063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887)⟩,⟨powerIntervalFromScaled (41442113895953933/62500000000000000:ℚ) (5467491525960,5472422058293), powerIntervalFromScaled (840265305481888921/1000000000000000000:ℚ) (7743390987598,7746348072562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (67673490591410183/62500000000000000:ℚ) (11237716581673,11239677423256), powerIntervalFromScaled (1272602237715788921/1000000000000000000:ℚ) (14243427090110,14250961825097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30377110633744,30535985396595), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958)⟩,⟨powerIntervalFromScaled (212298337452609451/200000000000000000:ℚ) (10915085878776,10916514956608), powerIntervalFromScaled (1269155504468567079/1000000000000000000:ℚ) (14186859155990,14194279511753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563)⟩,⟨powerIntervalFromScaled (140487661922689451/200000000000000000:ℚ) (5951045276099,5955658303256), powerIntervalFromScaled (885170564029067079/1000000000000000000:ℚ) (8359051345531,8361288481006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (226123241517229451/200000000000000000:ℚ) (11973713294113,11976938524552), powerIntervalFromScaled (1326161868650967079/1000000000000000000:ℚ) (15131592517226,15140966402553)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923)⟩,⟨powerIntervalFromScaled (22431362318906879/20000000000000000:ℚ) (11833376179070,11836354960602), powerIntervalFromScaled (1335670074919823051/1000000000000000000:ℚ) (15291043997639,15300756470970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456)⟩,⟨powerIntervalFromScaled (14826532966922879/20000000000000000:ℚ) (6441414709628,6445645849776), powerIntervalFromScaled (929625600873123051/1000000000000000000:ℚ) (8983162115212,8984600367027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (23559995448514879/20000000000000000:ℚ) (12717174489119,12721745756558), powerIntervalFromScaled (1379292195158923051/1000000000000000000:ℚ) (16029361450963,16040673784489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959)⟩,⟨powerIntervalFromScaled (4616189808303147/3906250000000000:ℚ) (12776537284291,12781218886686), powerIntervalFromScaled (1402323844840833171/1000000000000000000:ℚ) (16423625310444,16435813000765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266)⟩,⟨powerIntervalFromScaled (12183311178884463/15625000000000000:ℚ) (6937698301167,6941486213103), powerIntervalFromScaled (973622411171533171/1000000000000000000:ℚ) (9614797054213,9615360933789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (9569682266246919/7812500000000000:ℚ) (13467258973015,13473254274052), powerIntervalFromScaled (1431984906977033171/1000000000000000000:ℚ) (16935845017358,16949191088434)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34903663099580,35109100121366)⟩,⟨powerIntervalFromScaled (6389473882343527/5000000000000000:ℚ) (14330427884763,14338139190055), powerIntervalFromScaled (1401001170656335229/1000000000000000000:ℚ) (16400900842289,16413037690572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643)⟩,⟨powerIntervalFromScaled (4267630350723527/5000000000000000:ℚ) (7923630303722,7926383926235), powerIntervalFromScaled (960746645984035229/1000000000000000000:ℚ) (9428530939031,9429359287450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6536232790954527/5000000000000000:ℚ) (14815972864071,14824683994886), powerIntervalFromScaled (1423464729158035229/1000000000000000000:ℚ) (16788196815502,16801206568437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34903663099580,35109100121366), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408)⟩,⟨powerIntervalFromScaled (1308724671553013659/1000000000000000000:ℚ) (14840560171986,14849322573426), powerIntervalFromScaled (35843635903358239/25000000000000000:ℚ) (16966404938782,16979820861802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043)⟩,⟨powerIntervalFromScaled (872958117018013659/1000000000000000000:ℚ) (8190129748864,8192571370459), powerIntervalFromScaled (24544694409945739/25000000000000000:ℚ) (9733522222607,9733914717001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1330952099768013659/1000000000000000000:ℚ) (15211857584983,15221401596517), powerIntervalFromScaled (36221662241158239/25000000000000000:ℚ) (17229602924752,17243623848254)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36258340781518,36478271783785)⟩,⟨powerIntervalFromScaled (1339577964151390817/1000000000000000000:ℚ) (15356733003362,15366585690407), powerIntervalFromScaled (1466520102787404643/1000000000000000000:ℚ) (17538510338691,17553249012148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021)⟩,⟨powerIntervalFromScaled (892266730487590817/1000000000000000000:ℚ) (8457709711575,8459825055995), powerIntervalFromScaled (1002709039011004643/1000000000000000000:ℚ) (10039774598353,10039834186456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1354538802026290817/1000000000000000000:ℚ) (15609041676213,15619436816692), powerIntervalFromScaled (1474153389457304643/1000000000000000000:ℚ) (17672619819367,17687672644685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36258340781518,36478271783785), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (685227039075787231/500000000000000000:ℚ) (15878879594837,15889861636373), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (455725564989387231/500000000000000000:ℚ) (8726274590924,8728049762973), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (689002925799337231/500000000000000000:ℚ) (16007431475991,16018695543263), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934)⟩,⟨powerIntervalFromScaled (51103423941030311/200000000000000000:ℚ) (1346521933538,1350558693345), powerIntervalFromScaled (34369435121507899/62500000000000000:ℚ) (4153018976151,4158470976008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634), powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096)⟩,⟨powerIntervalFromScaled (72150775697790311/200000000000000000:ℚ) (2235264153531,2240269495761), powerIntervalFromScaled (39363833227857899/62500000000000000:ℚ) (5069360987932,5074505236438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934), powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767)⟩,⟨powerIntervalFromScaled (99123225620601073/250000000000000000:ℚ) (2568109561643,2573326891423), powerIntervalFromScaled (269502442994657383/500000000000000000:ℚ) (4032551161574,4038022467187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1973315087568,1988336619353)⟩,⟨powerIntervalFromScaled (128615415730951073/250000000000000000:ℚ) (3765633091460,3771127791621), powerIntervalFromScaled (321977524857207383/500000000000000000:ℚ) (5237407626093,5242467154767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299)⟩,⟨powerIntervalFromScaled (142049767582301073/250000000000000000:ℚ) (4357551679272,4362959032739), powerIntervalFromScaled (347555888623807383/500000000000000000:ℚ) (5860057788826,5864735186873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (26149237745391207/62500000000000000:ℚ) (2779179403893,2784497170473), powerIntervalFromScaled (556742561368912221/1000000000000000000:ℚ) (4229055203449,4234492323015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1973315087568,1988336619353), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (34328097289672457/62500000000000000:ℚ) (4145680915632,4151134242201), powerIntervalFromScaled (674508422178512221/1000000000000000000:ℚ) (5606602421960,5611447913533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (37735280132447457/62500000000000000:ℚ) (4764183511409,4769460156207), powerIntervalFromScaled (728052701541912221/1000000000000000000:ℚ) (6272642345460,6277011429817)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100)⟩,⟨powerIntervalFromScaled (18359118154501313/40000000000000000:ℚ) (3184260906653,3189705758898), powerIntervalFromScaled (264179134085612207/500000000000000000:ℚ) (3916047899910,3921532767057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197)⟩,⟨powerIntervalFromScaled (23853703810113313/40000000000000000:ℚ) (4678372657250,4683681352834), powerIntervalFromScaled (329557208191712207/500000000000000000:ℚ) (5419583180341,5424541783992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531)⟩,⟨powerIntervalFromScaled (457736335402903277/1000000000000000000:ℚ) (3171610813914,3177052915961), powerIntervalFromScaled (526062419467589741/1000000000000000000:ℚ) (3891068388857,3896555495300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142)⟩,⟨powerIntervalFromScaled (601639595741803277/1000000000000000000:ℚ) (4739564976550,4744851054285), powerIntervalFromScaled (663374916005189741/1000000000000000000:ℚ) (5471140232054,5476068600733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4614565416069,4631272008225)⟩,⟨powerIntervalFromScaled (235354795796940123/500000000000000000:ℚ) (3304577802405,3310045102572), powerIntervalFromScaled (506102884900056561/1000000000000000000:ℚ) (3676070193068,3681566509861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3142371970546,3159416310578)⟩,⟨powerIntervalFromScaled (308947580679290123/500000000000000000:ℚ) (4928930857333,4934139537768), powerIntervalFromScaled (650010531785856561/1000000000000000000:ℚ) (5309939735096,5314960195899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341)⟩,⟨powerIntervalFromScaled (335562590791140123/500000000000000000:ℚ) (5565326394530,5570197661977), powerIntervalFromScaled (703627242282956561/1000000000000000000:ℚ) (5965852700629,5970455054777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4614565416069,4631272008225), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958)⟩,⟨powerIntervalFromScaled (93415647010965359/200000000000000000:ℚ) (3267183254877,3272644290163), powerIntervalFromScaled (502171629115035819/1000000000000000000:ℚ) (3634186274319,3639682233927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3142371970546,3159416310578), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284)⟩,⟨powerIntervalFromScaled (123510916024445359/200000000000000000:ℚ) (4924939071969,4930149497433), powerIntervalFromScaled (649390973667335819/1000000000000000000:ℚ) (5302504087702,5307528621910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (134043977841165359/200000000000000000:ℚ) (5554298232714,5559176309799), powerIntervalFromScaled (702560065060535819/1000000000000000000:ℚ) (5952561124846,5957173061921)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777)⟩,⟨powerIntervalFromScaled (231243388952962803/500000000000000000:ℚ) (3220097008987,3225549245765), powerIntervalFromScaled (497277737747900487/1000000000000000000:ℚ) (3582261132852,3587755648152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996)⟩,⟨powerIntervalFromScaled (308131110242012803/500000000000000000:ℚ) (4909801362750,4915018361834), powerIntervalFromScaled (647817979356500487/1000000000000000000:ℚ) (5283640706919,5288675505036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606)⟩,⟨powerIntervalFromScaled (114234318549733271/250000000000000000:ℚ) (3163478180012,3168918474210), powerIntervalFromScaled (491423519575527763/1000000000000000000:ℚ) (3520461270434,3525952600761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790)⟩,⟨powerIntervalFromScaled (153504999495133271/250000000000000000:ℚ) (4883573041490,4888801265337), powerIntervalFromScaled (645293703296727763/1000000000000000000:ℚ) (5253414464466,5258465499565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542)⟩,⟨powerIntervalFromScaled (225215944757578549/500000000000000000:ℚ) (3097516995951,3102941466663), powerIntervalFromScaled (19384456447042557/40000000000000000:ℚ) (3448983511155,3454469135684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173)⟩,⟨powerIntervalFromScaled (305414972276028549/500000000000000000:ℚ) (4846334951261,4851578750278), powerIntervalFromScaled (25672817329590557/40000000000000000:ℚ) (5211915436223,5216988340815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421)⟩,⟨powerIntervalFromScaled (330587319013628549/500000000000000000:ℚ) (5444494809057,5449438894548), powerIntervalFromScaled (27720836322626557/40000000000000000:ℚ) (5834173757125,5838869083679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936)⟩,⟨powerIntervalFromScaled (221486454041385329/500000000000000000:ℚ) (3022435599936,3027839503918), powerIntervalFromScaled (953687970893499/2000000000000000:ℚ) (3368055746873,3373532238895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751)⟩,⟨powerIntervalFromScaled (303347107700635329/500000000000000000:ℚ) (4798193597176,4803456898435), powerIntervalFromScaled (1274801196932099/2000000000000000:ℚ) (5159259042222,5164358985873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (328027326083585329/500000000000000000:ℚ) (5382652793152,5387632604712), powerIntervalFromScaled (1375468342040699/2000000000000000:ℚ) (5768889869638,5773629652182)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914)⟩,⟨powerIntervalFromScaled (103565669517467389/250000000000000000:ℚ) (2739006666965,2744307220229), powerIntervalFromScaled (478422714045139759/1000000000000000000:ℚ) (3384454558191,3389933133107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751), powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844)⟩,⟨powerIntervalFromScaled (146163439644217389/250000000000000000:ℚ) (4544242901963,4549596973617), powerIntervalFromScaled (642335531949739759/1000000000000000000:ℚ) (5218063251599,5223132947383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (157931591490267389/250000000000000000:ℚ) (5091909167100,5097042524958), powerIntervalFromScaled (691695843646639759/1000000000000000000:ℚ) (5817789011064,5822495597966)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622)⟩,⟨powerIntervalFromScaled (393853004799810653/1000000000000000000:ℚ) (2543022496946,2548226206151), powerIntervalFromScaled (228499603157274833/500000000000000000:ℚ) (3164108270210,3169548705589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555)⟩,⟨powerIntervalFromScaled (570944099506510653/1000000000000000000:ℚ) (4388521988742,4393921315728), powerIntervalFromScaled (313824872096774833/500000000000000000:ℚ) (5043696887538,5048853349517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016)⟩,⟨powerIntervalFromScaled (615299714060410653/1000000000000000000:ℚ) (4898536978684,4903758824194), powerIntervalFromScaled (337371074522524833/500000000000000000:ℚ) (5609457520335,5614301212165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622), powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780)⟩,⟨powerIntervalFromScaled (92417017240739921/250000000000000000:ℚ) (2316897099497,2321960893003), powerIntervalFromScaled (431819230626734721/1000000000000000000:ℚ) (2911268432479,2916636748541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (609240392506834721/1000000000000000000:ℚ) (4827813837661,4833065224505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (148673519381539921/250000000000000000:ℚ) (4659380456710,4664695930000), powerIntervalFromScaled (653632677408234721/1000000000000000000:ℚ) (5353477587645,5358473886382)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223266115240112769/500000000000000000:ℚ) (3058189973601,3063604014813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (315377982260512769/500000000000000000:ℚ) (5080419402307,5085558328318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (336005834800762769/500000000000000000:ℚ) (5576132254104,5580996817553)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4575933574629/10000000000000:ℚ) (3170155132207,3175596912953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629), powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933)⟩,⟨powerIntervalFromScaled (157293339495128549/500000000000000000:ℚ) (1827837849463,1832481284176), powerIntervalFromScaled (689056435052034721/1000000000000000000:ℚ) (5785195983096,5789924764547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281)⟩,⟨powerIntervalFromScaled (9831859907478549/500000000000000000:ℚ) (31086351351,31355460993), powerIntervalFromScaled (363159812286834721/1000000000000000000:ℚ) (2257204567885,2262226051064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939)⟩,⟨powerIntervalFromScaled (45186843003578549/500000000000000000:ℚ) (292361961666,293907827698), powerIntervalFromScaled (481490987752634721/1000000000000000000:ℚ) (3416398486136,3421880778284)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203)⟩,⟨powerIntervalFromScaled (273876207852240123/500000000000000000:ℚ) (4129085984084,4134542239445), powerIntervalFromScaled (763354467771327763/1000000000000000000:ℚ) (6724626288127,6728611210989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16845856585437,16887153341751)⟩,⟨powerIntervalFromScaled (112095092163290123/500000000000000000:ℚ) (1111070855007,1114721568690), powerIntervalFromScaled (422790771726127763/1000000000000000000:ℚ) (2822263536961,2827598800781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673)⟩,⟨powerIntervalFromScaled (170853692327390123/500000000000000000:ℚ) (2064014536032,2068882581507), powerIntervalFromScaled (567690124418327763/1000000000000000000:ℚ) (4351817291584,4357226095237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (25490392251253313/40000000000000000:ℚ) (5157584501824,5162685292238), powerIntervalFromScaled (870349353414789741/1000000000000000000:ℚ) (8154188604030,8156673067083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16845856585437,16887153341751), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (11970640460649313/40000000000000000:ℚ) (1698536767167,1703038252413), powerIntervalFromScaled (515040530141189741/1000000000000000000:ℚ) (3771861016056,3777355484660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (17724301111745313/40000000000000000:ℚ) (3023785446038,3029189744161), powerIntervalFromScaled (688509863465489741/1000000000000000000:ℚ) (5778453898720,5783187237116)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275)⟩,⟨powerIntervalFromScaled (761455721907777249/1000000000000000000:ℚ) (6700061121679,6704068116561), powerIntervalFromScaled (889725192562812221/1000000000000000000:ℚ) (8422332078477,8424491294010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19047842909814,19105553798370)⟩,⟨powerIntervalFromScaled (408959061885777249/1000000000000000000:ℚ) (2687632596519,2692909852756), powerIntervalFromScaled (527015310772312221/1000000000000000000:ℚ) (3901429927453,3906916134000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (14535494113/10278988800:ℚ) (20918047088657,20990652085284)⟩,⟨powerIntervalFromScaled (581091838724277249/1000000000000000000:ℚ) (4503618268595,4508984925614), powerIntervalFromScaled (715525139463712221/1000000000000000000:ℚ) (6114679168139,6119171227616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326)⟩,⟨powerIntervalFromScaled (50360928897041207/62500000000000000:ℚ) (7280858565756,7284308788411), powerIntervalFromScaled (469448266430998657/500000000000000000:ℚ) (9115116253381,9116377162907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19047842909814,19105553798370), powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656)⟩,⟨powerIntervalFromScaled (27875046743741207/62500000000000000:ℚ) (3052842556839,3058255121807), powerIntervalFromScaled (284383494297498657/500000000000000000:ℚ) (4363953366703,4369359087924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (20918047088657,20990652085284), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (39563822861509957/62500000000000000:ℚ) (5107252787203,5112378648945), powerIntervalFromScaled (386411737521748657/500000000000000000:ℚ) (6847560028362,6851432492899)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504)⟩,⟨powerIntervalFromScaled (84925145303740681/100000000000000000:ℚ) (7865385385028,7868205432526), powerIntervalFromScaled (493629093786407383/500000000000000000:ℚ) (9813322466272,9813598550544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147)⟩,⟨powerIntervalFromScaled (48218289898320681/100000000000000000:ℚ) (3423615240273,3429098310309), powerIntervalFromScaled (304845329618557383/500000000000000000:ℚ) (4833057947113,4838307196267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657)⟩,⟨powerIntervalFromScaled (68458790529050681/100000000000000000:ℚ) (5730149410864,5734915053959), powerIntervalFromScaled (414900893194057383/500000000000000000:ℚ) (7602110210222,7605222412360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152)⟩,⟨powerIntervalFromScaled (913626898633598723/1000000000000000000:ℚ) (8756902413956,8758638001771), powerIntervalFromScaled (990629336588909283/1000000000000000000:ℚ) (9862603042278,9862806753902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20992783792027,21066000919834)⟩,⟨powerIntervalFromScaled (539247180581098723/1000000000000000000:ℚ) (4035215205982,4040686142168), powerIntervalFromScaled (609336031357109283/1000000000000000000:ℚ) (4828927559945,4834178493506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657), powerIntervalFromScaled (30554201911/20557977600:ℚ) (23256956667813,23349295918574)⟩,⟨powerIntervalFromScaled (757535382883098723/1000000000000000000:ℚ) (6649432418801,6653484479703), powerIntervalFromScaled (837665531231109283/1000000000000000000:ℚ) (7708210697368,7711206770211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819)⟩,⟨powerIntervalFromScaled (233808799148926073/250000000000000000:ℚ) (9062930637067,9064262025207), powerIntervalFromScaled (31677151390343161/31250000000000000:ℚ) (10201200527874,10201504367770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20992783792027,21066000919834), powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385)⟩,⟨powerIntervalFromScaled (139298426015451073/250000000000000000:ℚ) (4234091950993,4239528012398), powerIntervalFromScaled (19645165117111911/31250000000000000:ℚ) (5055457136162,5060608025600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (23256956667813,23349295918574), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (195902747910101073/250000000000000000:ℚ) (6988475598003,6992215108573), powerIntervalFromScaled (845039861439923/976562500000000:ℚ) (8085052744749,8087618951853)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155)⟩,⟨powerIntervalFromScaled (191325317043153157/200000000000000000:ℚ) (9369174783053,9370086260448), powerIntervalFromScaled (64780994961876649/62500000000000000:ℚ) (10540037948505,10540866850405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21798893608810,21878792323511)⟩,⟨powerIntervalFromScaled (114983846216053157/200000000000000000:ℚ) (4433494721354,4438881812718), powerIntervalFromScaled (40483603582851649/62500000000000000:ℚ) (5282678059935,5287713379154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24229407944163,24330286803983)⟩,⟨powerIntervalFromScaled (161918172603373157/200000000000000000:ℚ) (7331583814683,7334982046324), powerIntervalFromScaled (55805444085801649/62500000000000000:ℚ) (8466352380649,8468456973892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368)⟩,⟨powerIntervalFromScaled (244449873690268119/250000000000000000:ℚ) (9675474080356,9675950641258), powerIntervalFromScaled (132388601147712569/125000000000000000:ℚ) (10879152312562,10880523040557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21798893608810,21878792323511), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317)⟩,⟨powerIntervalFromScaled (148105555547218119/250000000000000000:ℚ) (4633247408436,4638572018815), powerIntervalFromScaled (83326429034575069/125000000000000000:ℚ) (5510409969993,5515314822719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24229407944163,24330286803983), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395)⟩,⟨powerIntervalFromScaled (208868413931043119/250000000000000000:ℚ) (7678589910949,7681618624826), powerIntervalFromScaled (115045361060550069/125000000000000000:ℚ) (8851940526157,8853552269857)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722)⟩,⟨powerIntervalFromScaled (62422024656996843/62500000000000000:ℚ) (9981672012744,9981699350250), powerIntervalFromScaled (1081505805817609101/1000000000000000000:ℚ) (11218381100979,11220309678801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939)⟩,⟨powerIntervalFromScaled (38106323529646843/62500000000000000:ℚ) (4833180459676,4838429658787), powerIntervalFromScaled (685264932339309101/1000000000000000000:ℚ) (5738478706366,5743238822264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523)⟩,⟨powerIntervalFromScaled (53828629065521843/62500000000000000:ℚ) (8029332687538,8031964135060), powerIntervalFromScaled (947746704397709101/1000000000000000000:ℚ) (9241653742462,9242741913870)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087)⟩,⟨powerIntervalFromScaled (1031692831735844877/1000000000000000000:ℚ) (10468449968108,10469166560335), powerIntervalFromScaled (1080720931932920163/1000000000000000000:ℚ) (11206437275952,11208345948883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22829221048395,22917864640927)⟩,⟨powerIntervalFromScaled (638963670543644877/1000000000000000000:ℚ) (5177861418584,5182951901104), powerIntervalFromScaled (682606676816920163/1000000000000000000:ℚ) (5705797069213,5710578768454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523), powerIntervalFromScaled (12755637691/8223191040:ℚ) (25474732006415,25586815755292)⟩,⟨powerIntervalFromScaled (899151861875444877/1000000000000000000:ℚ) (8553786821537,8555781911948), powerIntervalFromScaled (949501788253420163/1000000000000000000:ℚ) (9266813630437,9267867146732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087), powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035)⟩,⟨powerIntervalFromScaled (1042132796805705591/1000000000000000000:ℚ) (10624251115373,10625213065486), powerIntervalFromScaled (272906133021596301/250000000000000000:ℚ) (11372725127723,11374912632409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22829221048395,22917864640927), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148)⟩,⟨powerIntervalFromScaled (647563173946305591/1000000000000000000:ℚ) (5280587097011,5285623547212), powerIntervalFromScaled (172908952899421301/250000000000000000:ℚ) (5817047048739,5821754143923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/8223191040:ℚ) (25474732006415,25586815755292), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (912114269748305591/1000000000000000000:ℚ) (8735605832920,8737368961968), powerIntervalFromScaled (240744104591446301/250000000000000000:ℚ) (9460704332073,9461487388244)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926)⟩,⟨powerIntervalFromScaled (1052517073940438863/1000000000000000000:ℚ) (10779946433809,10781156993337), powerIntervalFromScaled (1102473078061908923/1000000000000000000:ℚ) (11538945457793,11541415320426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23248425824881,23340691002332)⟩,⟨powerIntervalFromScaled (656106000787838863/1000000000000000000:ℚ) (5383271888930,5388251348073), powerIntervalFromScaled (700608812302508923/1000000000000000000:ℚ) (5928282991422,5932912318113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (64371473929/41115955200:ℚ) (25982141127935,26098873843706)⟩,⟨powerIntervalFromScaled (925051534993838863/1000000000000000000:ℚ) (8918285830577,8919810217033), powerIntervalFromScaled (976427096439908923/1000000000000000000:ℚ) (9655524938903,9656030270844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152)⟩,⟨powerIntervalFromScaled (132855685490521709/125000000000000000:ℚ) (10935517801494,10936980136244), powerIntervalFromScaled (222653274552395599/200000000000000000:ℚ) (11705079484698,11707835142218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23248425824881,23340691002332), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950)⟩,⟨powerIntervalFromScaled (83073996924171709/125000000000000000:ℚ) (5485896693984,5490816275193), powerIntervalFromScaled (141905097128355599/200000000000000000:ℚ) (6039485241322,6044033710482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64371473929/41115955200:ℚ) (25982141127935,26098873843706), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004)⟩,⟨powerIntervalFromScaled (117245438212346709/125000000000000000:ℚ) (9101808579210,9103087503659), powerIntervalFromScaled (197970731029435599/200000000000000000:ℚ) (9851256888671,9851477295666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152)⟩,⟨powerIntervalFromScaled (42924713984634889/40000000000000000:ℚ) (11090947318922,11092664509415), powerIntervalFromScaled (562002110685713397/500000000000000000:ℚ) (11871108648503,11874153449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23671679533334,23767637591229)⟩,⟨powerIntervalFromScaled (26920836965434889/40000000000000000:ℚ) (5588442726966,5593299614880), powerIntervalFromScaled (359192820289563397/500000000000000000:ℚ) (6150634451464,6155099049113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26494862434078,26616340478350)⟩,⟨powerIntervalFromScaled (38034001275402889/40000000000000000:ℚ) (9286156123628,9287182928404), powerIntervalFromScaled (501627964645613397/500000000000000000:ℚ) (10047810237887,10047881893220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424)⟩,⟨powerIntervalFromScaled (541666997952215411/500000000000000000:ℚ) (11246217304334,11248192346249), powerIntervalFromScaled (283671607826662721/250000000000000000:ℚ) (12037014606213,12040351809385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23671679533334,23767637591229), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170)⟩,⟨powerIntervalFromScaled (340696337695465411/500000000000000000:ℚ) (5690891508597,5695682959009), powerIntervalFromScaled (181797272070312721/250000000000000000:ℚ) (6261711575043,6266089361906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26494862434078,26616340478350), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (481855482732665411/500000000000000000:ℚ) (9471310779577,9472078868693), powerIntervalFromScaled (254158438939612721/250000000000000000:ℚ) (10245011137952,10245381929694)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539)⟩,⟨powerIntervalFromScaled (54674687483211059/50000000000000000:ℚ) (11401310289218,11403546093834), powerIntervalFromScaled (143164101520994063/125000000000000000:ℚ) (12202779227389,12206412004909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24098986634746,24198709296564)⟩,⟨powerIntervalFromScaled (34485352974681059/50000000000000000:ℚ) (5793224856784,5797948196263), powerIntervalFromScaled (91991955258806563/125000000000000000:ℚ) (6372697857079,6376985968230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (3856355581/2418585600:ℚ) (27012902264376,27139222610577)⟩,⟨powerIntervalFromScaled (48827308010021059/50000000000000000:ℚ) (9657255125037,9657757964102), powerIntervalFromScaled (128748371683969063/125000000000000000:ℚ) (10443062293214,10443739232224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158)⟩,⟨powerIntervalFromScaled (551798469856549953/500000000000000000:ℚ) (11556209013989,11558708408633), powerIntervalFromScaled (231176635138392103/200000000000000000:ℚ) (12368384589900,12372316025877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24098986634746,24198709296564), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014)⟩,⟨powerIntervalFromScaled (348981954347849953/500000000000000000:ℚ) (5895424878290,5900077503809), powerIntervalFromScaled (148925023475512103/200000000000000000:ℚ) (6483574826474,6487770470963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (27012902264376,27139222610577), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687)⟩,⟨powerIntervalFromScaled (494677735829349953/500000000000000000:ℚ) (9843971991933,9844203108069), powerIntervalFromScaled (208663084668972103/200000000000000000:ℚ) (10641946249982,10642936283959)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044)⟩,⟨powerIntervalFromScaled (1113643396770756277/1000000000000000000:ℚ) (11710896423823,11713662152318), powerIntervalFromScaled (1166397335706482341/1000000000000000000:ℚ) (12533812975849,12538046067253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24530351557492,24633910971947)⟩,⟨powerIntervalFromScaled (706163057125556277/1000000000000000000:ℚ) (5997473960848,6002053339388), powerIntervalFromScaled (753257331696782341/1000000000000000000:ℚ) (6594324288451,6598424748924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27536266908194,27667527137357)⟩,⟨powerIntervalFromScaled (1002138757176356277/1000000000000000000:ℚ) (10031397439994,10031444458256), powerIntervalFromScaled (1056618948237782341/1000000000000000000:ℚ) (10841645795928,10842955809486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075)⟩,⟨powerIntervalFromScaled (224726590683850311/200000000000000000:ℚ) (11865355664652,11868390387774), powerIntervalFromScaled (1176855108086470831/1000000000000000000:ℚ) (12699046867647,12703584524733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24530351557492,24633910971947), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631)⟩,⟨powerIntervalFromScaled (142860868149550311/200000000000000000:ℚ) (6099354765626,6103858433780), powerIntervalFromScaled (761832104542070831/1000000000000000000:ℚ) (6704928317351,6708930949671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27536266908194,27667527137357), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (202979175163590311/200000000000000000:ℚ) (10219324337709,10219655840506), powerIntervalFromScaled (1069897392914970831/1000000000000000000:ℚ) (11042143952861,11043780767610)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258)⟩,⟨powerIntervalFromScaled (1133565444064224299/1000000000000000000:ℚ) (12019570079305,12022876375235), powerIntervalFromScaled (593628155355553021/500000000000000000:ℚ) (12864068944220,12868913990970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24965778697839,25073247436196)⟩,⟨powerIntervalFromScaled (722387597325424299/1000000000000000000:ℚ) (6201050220076,6205475783646), powerIntervalFromScaled (385174628702453021/500000000000000000:ℚ) (6815369249783,6819271482629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (889928211/548212736:ℚ) (28064962605569,28201260902184)⟩,⟨powerIntervalFromScaled (1027626688340324299/1000000000000000000:ℚ) (10407967410301,10408589686562), powerIntervalFromScaled (541575302001853021/500000000000000000:ℚ) (11243423969822,11245394344451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742)⟩,⟨powerIntervalFromScaled (57172035244869253/50000000000000000:ℚ) (12173523203784,12177103568565), powerIntervalFromScaled (1197600763422468557/1000000000000000000:ℚ) (13028862077358,13034017251917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24965778697839,25073247436196), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647)⟩,⟨powerIntervalFromScaled (36520633319119253/50000000000000000:ℚ) (6302543511106,6306888644689), powerIntervalFromScaled (778808613712968557/1000000000000000000:ℚ) (6925629678065,6929429012539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28064962605569,28201260902184), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057)⟩,⟨powerIntervalFromScaled (52016552857769253/50000000000000000:ℚ) (10597310491256,10598229768807), powerIntervalFromScaled (1096378429953968557/1000000000000000000:ℚ) (11445469316481,11447779946854)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834)⟩,⟨powerIntervalFromScaled (72078660866260269/62500000000000000:ℚ) (12327198763681,12331055611679), powerIntervalFromScaled (603944143992876631/500000000000000000:ℚ) (13193409328201,13198877283317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25405272420442,25516723473881)⟩,⟨powerIntervalFromScaled (46148711822991519/62500000000000000:ℚ) (6403818078582,6408080525152), powerIntervalFromScaled (393604999395226631/500000000000000000:ℚ) (7035692443988,7039386453205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974)⟩,⟨powerIntervalFromScaled (65813052893479019/62500000000000000:ℚ) (10787337631924,10788560077601), powerIntervalFromScaled (554790360499876631/500000000000000000:ℚ) (11648263676839,11650921196086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007)⟩,⟨powerIntervalFromScaled (145377361326034407/125000000000000000:ℚ) (12480580670708,12484716335075), powerIntervalFromScaled (609059354024961791/500000000000000000:ℚ) (13357693943836,13363477247302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25405272420442,25516723473881), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700)⟩,⟨powerIntervalFromScaled (93285951077596907/125000000000000000:ℚ) (6504857609114,6509035179602), powerIntervalFromScaled (397776619909611791/500000000000000000:ℚ) (7145540632847,7149126961522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (133207490172496907/125000000000000000:ℚ) (10978033095264,10979564815033), powerIntervalFromScaled (561378664560911791/500000000000000000:ℚ) (11851790943204,11854801921825)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917)⟩,⟨powerIntervalFromScaled (586360748238952217/500000000000000000:ℚ) (12633653019376,12638069752509), powerIntervalFromScaled (12282918491100551/10000000000000000:ℚ) (13521699354014,13527800489116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834)⟩,⟨powerIntervalFromScaled (377068584668002217/500000000000000000:ℚ) (6605646030139,6609736602997), powerIntervalFromScaled (8038381658017551/10000000000000000:ℚ) (7255157567745,7258633931776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923)⟩,⟨powerIntervalFromScaled (539142074790402217/500000000000000000:ℚ) (11169381349871,11171228388950), powerIntervalFromScaled (11359081080106551/10000000000000000:ℚ) (12056035210412,12059406156383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415)⟩,⟨powerIntervalFromScaled (1182366234452129873/1000000000000000000:ℚ) (12786400083757,12791100057769), powerIntervalFromScaled (619203769235378971/500000000000000000:ℚ) (13685409167989,13691830533954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951)⟩,⟨powerIntervalFromScaled (761927917531829873/1000000000000000000:ℚ) (6706167504258,6710169025029), powerIntervalFromScaled (406032303762178971/500000000000000000:ℚ) (7364526804142,7367890990185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1090881399592029873/1000000000000000000:ℚ) (11361367064253,11363535407243), powerIntervalFromScaled (574516456515778971/500000000000000000:ℚ) (12260980770319,12264718129197)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557)⟩,⟨powerIntervalFromScaled (148994118641059707/125000000000000000:ℚ) (12938806314378,12943791621562), powerIntervalFromScaled (1248465605210639621/1000000000000000000:ℚ) (13848807171459,13855551083904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672)⟩,⟨powerIntervalFromScaled (96207462627147207/125000000000000000:ℚ) (6806406423828,6810316904700), powerIntervalFromScaled (820232397522139621/1000000000000000000:ℚ) (7473632124643,7476881989685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355)⟩,⟨powerIntervalFromScaled (137931442699672207/125000000000000000:ℚ) (11553975101354,11556470672364), powerIntervalFromScaled (1162131601190439621/1000000000000000000:ℚ) (12466612106506,12470722261544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621)⟩,⟨powerIntervalFromScaled (37546296459010033/31250000000000000:ℚ) (13090856335223,13096128988523), powerIntervalFromScaled (1258465880147467881/1000000000000000000:ℚ) (14011877323605,14018946014988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590)⟩,⟨powerIntervalFromScaled (12145818268144079/15625000000000000:ℚ) (6906347405787,6910164925154), powerIntervalFromScaled (828341370044367881/1000000000000000000:ℚ) (7582457534004,7585591004929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (17437413238150329/15625000000000000:ℚ) (11747190513326,11750019176111), powerIntervalFromScaled (1175204031099967881/1000000000000000000:ℚ) (12672913889201,12677403161466)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115)⟩,⟨powerIntervalFromScaled (1210951694865641371/1000000000000000000:ℚ) (13242534940818,13248096874298), powerIntervalFromScaled (1268408195804688921/1000000000000000000:ℚ) (14174603754236,14181999374313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284)⟩,⟨powerIntervalFromScaled (784945772862941371/1000000000000000000:ℚ) (7005975286708,7009697988716), powerIntervalFromScaled (836391361021588921/1000000000000000000:ℚ) (7690987254362,7694002327512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545)⟩,⟨powerIntervalFromScaled (1128509989600041371/1000000000000000000:ℚ) (11940998536489,11944166094587), powerIntervalFromScaled (1188250062947688921/1000000000000000000:ℚ) (12879870970428,12884745618916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794)⟩,⟨powerIntervalFromScaled (305090855729438689/250000000000000000:ℚ) (13393827093433,13399680162748), powerIntervalFromScaled (159786548297426183/125000000000000000:ℚ) (14336970761037,14344695377316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331)⟩,⟨powerIntervalFromScaled (198124941130388689/250000000000000000:ℚ) (7105275118054,7108901212149), powerIntervalFromScaled (105547776004138683/125000000000000000:ℚ) (7799205720649,7802100461380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (285249510787613689/250000000000000000:ℚ) (12135384586519,12138896783388), powerIntervalFromScaled (150158694808088683/125000000000000000:ℚ) (13087468379336,13092734601101)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665)⟩,⟨powerIntervalFromScaled (153714565199569247/125000000000000000:ℚ) (13544717920363,13550863903236), powerIntervalFromScaled (322029571927351091/250000000000000000:ℚ) (14498962806877,14507018405076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326)⟩,⟨powerIntervalFromScaled (99999274751056747/125000000000000000:ℚ) (7204232161641,7207759922113), powerIntervalFromScaled (213078437568876091/250000000000000000:ℚ) (7907097576208,7909870118446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520)⟩,⟨powerIntervalFromScaled (144182310468219247/125000000000000000:ℚ) (12330334253827,12334196772992), powerIntervalFromScaled (303565595223726091/250000000000000000:ℚ) (13295691317722,13301355247996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008)⟩,⟨powerIntervalFromScaled (77438177695022683/62500000000000000:ℚ) (13695192711305,13701633308000), powerIntervalFromScaled (324471434310853937/250000000000000000:ℚ) (14660564517239,14668953001749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891)⟩,⟨powerIntervalFromScaled (50464308039935183/62500000000000000:ℚ) (7302831885283,7306259650802), powerIntervalFromScaled (215046457132928937/250000000000000000:ℚ) (8014647668571,8017296214359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (72868199286660183/62500000000000000:ℚ) (12525833299115,12530051764311), powerIntervalFromScaled (306807098741303937/250000000000000000:ℚ) (13504525155722,13510592868046)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379)⟩,⟨powerIntervalFromScaled (624123120573491349/500000000000000000:ℚ) (13845236915822,13851973749619), powerIntervalFromScaled (1307594574010667079/1000000000000000000:ℚ) (14821760677714,14830483872056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693)⟩,⟨powerIntervalFromScaled (407401906572841349/500000000000000000:ℚ) (7401059958625,7404386131778), powerIntervalFromScaled (867998285142067079/1000000000000000000:ℚ) (8121841045433,8124363864478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846)⟩,⟨powerIntervalFromScaled (589148018097841349/500000000000000000:ℚ) (12721867649124,12726447624443), powerIntervalFromScaled (1240167466857367079/1000000000000000000:ℚ) (13713955427687,13720432934042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629)⟩,⟨powerIntervalFromScaled (628711285373518809/500000000000000000:ℚ) (13994836140882,14001870758556), powerIntervalFromScaled (1317244638591751681/1000000000000000000:ℚ) (14982536231578,14991595878868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458)⟩,⟨powerIntervalFromScaled (411059354826168809/500000000000000000:ℚ) (7498902249135,7502125295956), powerIntervalFromScaled (875750963974651681/1000000000000000000:ℚ) (8228662950762,8231058379979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (595336453196268809/500000000000000000:ℚ) (12918423392534,12923370382578), powerIntervalFromScaled (1253079464179351681/1000000000000000000:ℚ) (13923967828200,13930861079140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911)⟩,⟨powerIntervalFromScaled (1266539688378349013/1000000000000000000:ℚ) (14143976148482,14151310020782), powerIntervalFromScaled (663417886545175553/500000000000000000:ℚ) (15142876277450,15152274040864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985)⟩,⟨powerIntervalFromScaled (829373477648049013/1000000000000000000:ℚ) (7596344818264,7599463267765), powerIntervalFromScaled (441721855198875553/500000000000000000:ℚ) (8335098821082,8337365264128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391)⟩,⟨powerIntervalFromScaled (1203021680268449013/1000000000000000000:ℚ) (13115486776032,13120806226060), powerIntervalFromScaled (632982127969175553/500000000000000000:ℚ) (14134548208256,14141863093042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694)⟩,⟨powerIntervalFromScaled (255119490372069451/200000000000000000:ℚ) (14292642853337,14300277375464), powerIntervalFromScaled (334091955276385183/250000000000000000:ℚ) (15302766067013,15312503530254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158)⟩,⟨powerIntervalFromScaled (167313595592469451/200000000000000000:ℚ) (7693373917753,7696386361449), powerIntervalFromScaled (222769092812985183/250000000000000000:ℚ) (8441134281882,8443270208698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (243068448032449451/200000000000000000:ℚ) (13313044200513,13318741496600), powerIntervalFromScaled (319705428128585183/250000000000000000:ℚ) (14345682571579,14353424918319)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694), powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771)⟩,⟨powerIntervalFromScaled (256919144070127409/200000000000000000:ℚ) (14440822320663,14448758812752), powerIntervalFromScaled (1345840627704623051/1000000000000000000:ℚ) (15462191002818,15472269670580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963)⟩,⟨powerIntervalFromScaled (168740414548287409/200000000000000000:ℚ) (7789975986097,7792881077526), powerIntervalFromScaled (898648794823823051/1000000000000000000:ℚ) (8546755144184,8548759090521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067)⟩,⟨powerIntervalFromScaled (245526893927567409/200000000000000000:ℚ) (13511082217458,13517162686649), powerIntervalFromScaled (1291651705634223051/1000000000000000000:ℚ) (14557357071082,14565532646872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275)⟩,⟨powerIntervalFromScaled (323383588580031097/250000000000000000:ℚ) (14588500763999,14596740471599), powerIntervalFromScaled (1355254039397663109/1000000000000000000:ℚ) (15621136636152,15631557934594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499)⟩,⟨powerIntervalFromScaled (212693906356056097/250000000000000000:ℚ) (7886137645129,7888934099377), powerIntervalFromScaled (906160830820063109/1000000000000000000:ℚ) (8651947401228,8653817968183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (309974563365131097/250000000000000000:ℚ) (13709587525410,13716056435875), powerIntervalFromScaled (1304454108347163109/1000000000000000000:ℚ) (14769558005462,14778172516521)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33533048886909,33724075403688)⟩,⟨powerIntervalFromScaled (260482643106121913/200000000000000000:ℚ) (14735664543123,14744208637684), powerIntervalFromScaled (1364607904111211177/1000000000000000000:ℚ) (15779588664965,15790353942175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992)⟩,⟨powerIntervalFromScaled (171557700143901913/200000000000000000:ℚ) (7981845696749,7984532289966), powerIntervalFromScaled (913612330341611177/1000000000000000000:ℚ) (8756697225285,8758433078824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567)⟩,⟨powerIntervalFromScaled (250426695515061913/200000000000000000:ℚ) (13908546966601,13915409527797), powerIntervalFromScaled (1317228794999111177/1000000000000000000:ℚ) (14982271815890,14991330907711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33533048886909,33724075403688), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849)⟩,⟨powerIntervalFromScaled (26224643340240879/20000000000000000:ℚ) (14882300162021,14891149741373), powerIntervalFromScaled (274780414232768499/200000000000000000:ℚ) (15937532931865,15948643458338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811)⟩,⟨powerIntervalFromScaled (17294811291680879/20000000000000000:ℚ) (8077087119783,8079662688695), powerIntervalFromScaled (184200629172008499/200000000000000000:ℚ) (8860990964601,8862590835084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (25286800581710879/20000000000000000:ℚ) (14107947523705,14115208886535), powerIntervalFromScaled (265995128242068499/200000000000000000:ℚ) (15195485082865,15204994340356)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34046697961837,34243094367971)⟩,⟨powerIntervalFromScaled (1319991073040361289/1000000000000000000:ℚ) (15028394266910,15037550355751), powerIntervalFromScaled (1383136391242033171/1000000000000000000:ℚ) (16094955422179,16106412391285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477)⟩,⟨powerIntervalFromScaled (871631684199961289/1000000000000000000:ℚ) (8171849066935,8174312508361), powerIntervalFromScaled (928333131192633171/1000000000000000000:ℚ) (8964815140435,8966277822139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1276517796231561289/1000000000000000000:ℚ) (14307776316692,14315441573667), powerIntervalFromScaled (1342694523851533171/1000000000000000000:ℚ) (15409184523143,15419149470775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34046697961837,34243094367971), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646)⟩,⟨powerIntervalFromScaled (10380389055595117/7812500000000000:ℚ) (15173933644337,15183397194715), powerIntervalFromScaled (696155358188207423/500000000000000000:ℚ) (16251842262059,16263646790520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679)⟩,⟨powerIntervalFromScaled (857872781205249/976562500000000:ℚ) (8266118861883,8268469132243), powerIntervalFromScaled (467801070739857423/500000000000000000:ℚ) (9068156444227,9069480794863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (1258463543330249/976562500000000:ℚ) (14508020599804,14516094785205), powerIntervalFromScaled (677692660510757423/500000000000000000:ℚ) (15623356986794,15633783088748)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999)⟩,⟨powerIntervalFromScaled (41248896317334551/31250000000000000:ℚ) (15027953398078,15037108558752), powerIntervalFromScaled (1427745653532703821/1000000000000000000:ℚ) (16862330513546,16875508888589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363)⟩,⟨powerIntervalFromScaled (13560422431690713/15625000000000000:ℚ) (8120036438423,8122561391624), powerIntervalFromScaled (967223520969103821/1000000000000000000:ℚ) (9522082560493,9522778759214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (40106968942684551/31250000000000000:ℚ) (14421483016290,14429379967703), powerIntervalFromScaled (1397949034364903821/1000000000000000000:ℚ) (16348501262698,16360521055991)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684)⟩,⟨powerIntervalFromScaled (6683656520568527/5000000000000000:ℚ) (15308873680074,15318624169275), powerIntervalFromScaled (1446004624288135229/1000000000000000000:ℚ) (17179690182934,17193595908629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208)⟩,⟨powerIntervalFromScaled (4404459195488527/5000000000000000:ℚ) (8299743023244,8302052538909), powerIntervalFromScaled (981665050440535229/1000000000000000000:ℚ) (9731734332495,9732129423867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6536232790954527/5000000000000000:ℚ) (14815972864071,14824683994886), powerIntervalFromScaled (1423464729158035229/1000000000000000000:ℚ) (16788196815502,16801206568437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254)⟩,⟨powerIntervalFromScaled (1353254398488513659/1000000000000000000:ℚ) (15587329372059,15597677590232), powerIntervalFromScaled (36600537710473239/25000000000000000:ℚ) (17494683177019,17509319517839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048)⟩,⟨powerIntervalFromScaled (893669576721513659/1000000000000000000:ℚ) (8477257295648,8479348304789), powerIntervalFromScaled (24896515844958239/25000000000000000:ℚ) (9939231841987,9939322289304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1330952099768013659/1000000000000000000:ℚ) (15211857584983,15221401596517), powerIntervalFromScaled (36221662241158239/25000000000000000:ℚ) (17229602924752,17243623848254)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365)⟩,⟨powerIntervalFromScaled (1369532950169890817/1000000000000000000:ℚ) (15863222073841,15874169871145), powerIntervalFromScaled (1481795176845404643/1000000000000000000:ℚ) (17807204085998,17822573708676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600)⟩,⟨powerIntervalFromScaled (906199255627790817/1000000000000000000:ℚ) (8652486526071,8654356404507), powerIntervalFromScaled (1009809165768904643/1000000000000000000:ℚ) (10144258173504,10144475414742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1354538802026290817/1000000000000000000:ℚ) (15609041676213,15619436816692), powerIntervalFromScaled (1474153389457304643/1000000000000000000:ℚ) (17672619819367,17687672644685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (692782980587787231/500000000000000000:ℚ) (16136455431772,16148004115947), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (459239949886687231/500000000000000000:ℚ) (8825340434188,8826986994476), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (689002925799337231/500000000000000000:ℚ) (16007431475991,16018695543263), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T5Pack4Fast.wy smallRowParametersB3T5Pack4Fast.wz smallRowParametersB3T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6756022273129/8000000000000:ℚ),(3746206273129/8000000000000:ℚ),(97947/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939)⟩,⟨powerIntervalFromScaled (31928992439145313/40000000000000000:ℚ) (7180829631792,7184380831430), powerIntervalFromScaled (891268808587589741/1000000000000000000:ℚ) (8443813215585,8445945819144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574)⟩,⟨powerIntervalFromScaled (28970105080605313/40000000000000000:ℚ) (6224590328260,6228997456344), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247)⟩,⟨powerIntervalFromScaled (30400102781913313/40000000000000000:ℚ) (6681280267878,6685304046933), powerIntervalFromScaled (864722423211089741/1000000000000000000:ℚ) (8076838118444,8079413979813)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939), powerIntervalFromScaled (16410832111/51394944000:ℚ) (868980116689,878957218833)⟩,⟨powerIntervalFromScaled (422970535266540123/500000000000000000:ℚ) (7820373336935,7823244277730), powerIntervalFromScaled (892675283238135819/1000000000000000000:ℚ) (8463401092072,8465509358094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574), powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447)⟩,⟨powerIntervalFromScaled (382501236435840123/500000000000000000:ℚ) (6745970746633,6749936382615), powerIntervalFromScaled (819132570386235819/1000000000000000000:ℚ) (7458910789137,7462176218660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622)⟩,⟨powerIntervalFromScaled (400619772377090123/500000000000000000:ℚ) (7220718132001,7224229312603), powerIntervalFromScaled (854704735715535819/1000000000000000000:ℚ) (7939714652086,7942449818623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (868980116689,878957218833), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (428229883295012803/500000000000000000:ℚ) (7963683518152,7966391091501), powerIntervalFromScaled (902557425882127763/1000000000000000000:ℚ) (8601437035356,8603371886777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799)⟩,⟨powerIntervalFromScaled (384242229401862803/500000000000000000:ℚ) (6791139360483,6795063850300), powerIntervalFromScaled (822025241062427763/1000000000000000000:ℚ) (7497649448414,7500873827780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622), powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491)⟩,⟨powerIntervalFromScaled (402384185117262803/500000000000000000:ℚ) (7267498253648,7270962082456), powerIntervalFromScaled (858110011630627763/1000000000000000000:ℚ) (7986242345440,7988923850575)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1140690457625,1152321238338)⟩,⟨powerIntervalFromScaled (436430398817778549/500000000000000000:ℚ) (8188788065338,8191231290438), powerIntervalFromScaled (35876579388854557/40000000000000000:ℚ) (8522527795292,8524562188247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074)⟩,⟨powerIntervalFromScaled (390671092230978549/500000000000000000:ℚ) (6958762438510,6962530338973), powerIntervalFromScaled (32372674020226557/40000000000000000:ℚ) (7327937679013,7331339665276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1692005926585,1706111768190)⟩,⟨powerIntervalFromScaled (408740872325178549/500000000000000000:ℚ) (7436831677074,7440120369005), powerIntervalFromScaled (33818968869910557/40000000000000000:ℚ) (7814032127860,7816910207406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1140690457625,1152321238338), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528)⟩,⟨powerIntervalFromScaled (437485721211785329/500000000000000000:ℚ) (8217901997586,8220310353824), powerIntervalFromScaled (1797743796231699/2000000000000000:ℚ) (8549873368017,8551873388225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845)⟩,⟨powerIntervalFromScaled (389946783845935329/500000000000000000:ℚ) (6939811973696,6943597881889), powerIntervalFromScaled (1615429110595499/2000000000000000:ℚ) (7306628412620,7310052288020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1692005926585,1706111768190), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154)⟩,⟨powerIntervalFromScaled (407887803030485329/500000000000000000:ℚ) (7414034764811,7417347372838), powerIntervalFromScaled (1687480702439699/2000000000000000:ℚ) (7790495349123,7793399858545)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1343822322036,1356485075084)⟩,⟨powerIntervalFromScaled (219015133413217389/250000000000000000:ℚ) (8232937672338,8235327960551), powerIntervalFromScaled (17996204734326439/20000000000000000:ℚ) (8562992121956,8564975605883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614)⟩,⟨powerIntervalFromScaled (194351977199967389/250000000000000000:ℚ) (6907333665315,6911150256498), powerIntervalFromScaled (16101518405904439/20000000000000000:ℚ) (7271579882808,7275039558764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326)⟩,⟨powerIntervalFromScaled (203229578932167389/250000000000000000:ℚ) (7375906629453,7379259003664), powerIntervalFromScaled (16817135886008439/20000000000000000:ℚ) (7751402191376,7754350364719)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1343822322036,1356485075084), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (876129253713167501/1000000000000000000:ℚ) (8233886695855,8236275842274), powerIntervalFromScaled (899730841552439759/1000000000000000000:ℚ) (8561881862699,8563866747277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157)⟩,⟨powerIntervalFromScaled (773886829125867501/1000000000000000000:ℚ) (6861409665502,6865269253126), powerIntervalFromScaled (801402786730239759/1000000000000000000:ℚ) (7222880030815,7226389033038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746)⟩,⟨powerIntervalFromScaled (808910594566967501/1000000000000000000:ℚ) (7322532918452,7325940465309), powerIntervalFromScaled (836824377159539759/1000000000000000000:ℚ) (7696839117246,7699847741268)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840)⟩,⟨powerIntervalFromScaled (875178988278010653/1000000000000000000:ℚ) (8220766637619,8223171554646), powerIntervalFromScaled (898635289102700639/1000000000000000000:ℚ) (8546566391886,8548570575826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2620411043210,2636861510024)⟩,⟨powerIntervalFromScaled (769332127259610653/1000000000000000000:ℚ) (6802149953875,6806064345592), powerIntervalFromScaled (796697200789300639/1000000000000000000:ℚ) (7160644505599,7164215830609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2276850229251,2292649018668)⟩,⟨powerIntervalFromScaled (803753376395210653/1000000000000000000:ℚ) (7254033030608,7257510535347), powerIntervalFromScaled (831644172220800639/1000000000000000000:ℚ) (7626926183796,7630011421035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (873211334131015839/1000000000000000000:ℚ) (8193621029266,8196058476743), powerIntervalFromScaled (448262700488824833/500000000000000000:ℚ) (8517095529913,8519136735536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2620411043210,2636861510024), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183)⟩,⟨powerIntervalFromScaled (763745789175315839/1000000000000000000:ℚ) (6729692606677,6733672960742), powerIntervalFromScaled (395480713039424833/500000000000000000:ℚ) (7085016940222,7088662912325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2276850229251,2292649018668), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640)⟩,⟨powerIntervalFromScaled (797447815429615839/1000000000000000000:ℚ) (7170560507715,7174121956667), powerIntervalFromScaled (412658753737374833/500000000000000000:ℚ) (7541817425419,7544994637251)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058)⟩,⟨powerIntervalFromScaled (217557027308789921/250000000000000000:ℚ) (8152519441710,8155005888654), powerIntervalFromScaled (893403256443762533/1000000000000000000:ℚ) (8473545218643,8475640854216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2932332456505,2949190765003)⟩,⟨powerIntervalFromScaled (189282500085164921/250000000000000000:ℚ) (6644204162540,6648260844579), powerIntervalFromScaled (784197958597662533/1000000000000000000:ℚ) (6996169323174,6999901451914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640), powerIntervalFromScaled (6851793563/12848736000:ℚ) (2604113257634,2620537808175)⟩,⟨powerIntervalFromScaled (197498824005864921/250000000000000000:ℚ) (7072303550905,7075961953710), powerIntervalFromScaled (817845978636562533/1000000000000000000:ℚ) (7441701358009,7444984927670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (866231365368973573/1000000000000000000:ℚ) (8097557643242,8100109130037), powerIntervalFromScaled (889271208229634721/1000000000000000000:ℚ) (8416017708185,8418184730769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2932332456505,2949190765003), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755)⟩,⟨powerIntervalFromScaled (749487160161573573/1000000000000000000:ℚ) (6545880091258,6550022531418), powerIntervalFromScaled (776409544708234721/1000000000000000000:ℚ) (6894302471767,6898131309843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6851793563/12848736000:ℚ) (2604113257634,2620537808175), powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536)⟩,⟨powerIntervalFromScaled (781397444983473573/1000000000000000000:ℚ) (6959485670557,6963252882240), powerIntervalFromScaled (809231464595334721/1000000000000000000:ℚ) (7326801613502,7330204769080)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909)⟩,⟨powerIntervalFromScaled (211911828804423941/250000000000000000:ℚ) (7843563239531,7846408008553), powerIntervalFromScaled (891071776740770989/1000000000000000000:ℚ) (8441070324688,8443206330828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3435413567337,3452608606332)⟩,⟨powerIntervalFromScaled (180892905218848941/250000000000000000:ℚ) (6215991474365,6220405352082), powerIntervalFromScaled (774539077270770989/1000000000000000000:ℚ) (6869909283023,6873760947345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536), powerIntervalFromScaled (3738482437/6424368000:ℚ) (3139141987672,3156183975638)⟩,⟨powerIntervalFromScaled (188303520986198941/250000000000000000:ℚ) (6593767936837,6597868882442), powerIntervalFromScaled (806416021279570989/1000000000000000000:ℚ) (7289373482548,7292815014522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (833692478623731291/1000000000000000000:ℚ) (7654546113003,7657601197006), powerIntervalFromScaled (35068136124472621/40000000000000000:ℚ) (8241817060352,8244196659173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3435413567337,3452608606332), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311)⟩,⟨powerIntervalFromScaled (702234906814331291/1000000000000000000:ℚ) (5948513197390,5953128044138), powerIntervalFromScaled (30111440597164621/40000000000000000:ℚ) (6588261941923,6592367684909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3738482437/6424368000:ℚ) (3139141987672,3156183975638), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3525531814727,3542749218156)⟩,⟨powerIntervalFromScaled (729127788729831291/1000000000000000000:ℚ) (6286258253330,6290616457678), powerIntervalFromScaled (31296526915824621/40000000000000000:ℚ) (6972783469068,6976537996452)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (195874829551588359/250000000000000000:ℚ) (6987012134116,6990753047394), powerIntervalFromScaled (216607830745602397/250000000000000000:ℚ) (8100304565406,8102852814765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602)⟩,⟨powerIntervalFromScaled (159283866439813359/250000000000000000:ℚ) (5156105777037,5161207314521), powerIntervalFromScaled (183768643920027397/250000000000000000:ℚ) (6361744038561,6366041129350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3525531814727,3542749218156), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373)⟩,⟨powerIntervalFromScaled (164265725770538359/250000000000000000:ℚ) (5394813149776,5399786019665), powerIntervalFromScaled (190491769965477397/250000000000000000:ℚ) (6706674027069,6710675093390)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (335351426706762769/500000000000000000:ℚ) (5560180774382,5565055223193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (345324326254062769/500000000000000000:ℚ) (5804850655491,5809566085588)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298)⟩,⟨powerIntervalFromScaled (1400049388351/5000000000000:ℚ) (1540388701731,1544696428571), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21531877034794687/40000000000000000:ℚ) (4024770316697,4030242686246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484102085081234721/1000000000000000000:ℚ) (3443658126729,3449143238183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649250590877034721/1000000000000000000:ℚ) (5300819741628,5305845196395)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288912499816312221/1000000000000000000:ℚ) (1612890877531,1617290302656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038)⟩,⟨powerIntervalFromScaled (30939650803576073/250000000000000000:ℚ) (464038975961,466170955722), powerIntervalFromScaled (627800345539112221/1000000000000000000:ℚ) (5045475370336,5050630992212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030)⟩,⟨powerIntervalFromScaled (71926331995201073/250000000000000000:ℚ) (1602997467951,1607384672265), powerIntervalFromScaled (856583524838312221/1000000000000000000:ℚ) (7965374584490,7968080207001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29630270239382899/62500000000000000:ℚ) (3339451368172,3344923941323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554)⟩,⟨powerIntervalFromScaled (53210485233510311/200000000000000000:ℚ) (1428889957942,1433046619032), powerIntervalFromScaled (52920462089370399/62500000000000000:ℚ) (7831057678621,7833916573951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030), powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533)⟩,⟨powerIntervalFromScaled (98593201713090311/200000000000000000:ℚ) (3536711149675,3542203473276), powerIntervalFromScaled (71775651432989149/62500000000000000:ℚ) (12251235675077,12254955494262)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320)⟩,⟨powerIntervalFromScaled (1213519897032977/7812500000000000:ℚ) (647985460565,650638145125), powerIntervalFromScaled (230436992858653021/500000000000000000:ℚ) (3203609429479,3209058343130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083)⟩,⟨powerIntervalFromScaled (16402184773010033/31250000000000000:ℚ) (3878113732241,3883601905837), powerIntervalFromScaled (425269456046803021/500000000000000000:ℚ) (7882913545920,7885713670997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525)⟩,⟨powerIntervalFromScaled (3218125694161801/3906250000000000:ℚ) (7521987797861,7525186233853), powerIntervalFromScaled (596094764518903021/500000000000000000:ℚ) (12942574644777,12947567041185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (42711457871769451/200000000000000000:ℚ) (1034504604179,1038014384016), powerIntervalFromScaled (539217581404288921/1000000000000000000:ℚ) (4034889731017,4040360712477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563)⟩,⟨powerIntervalFromScaled (119965090454969451/200000000000000000:ℚ) (4718578923967,4723872892163), powerIntervalFromScaled (945996241949488921/1000000000000000000:ℚ) (9216581882894,9217704486581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958)⟩,⟨powerIntervalFromScaled (187654424014929451/200000000000000000:ℚ) (9106209627998,9107482597849), powerIntervalFromScaled (1329981182388988921/1000000000000000000:ℚ) (15195577977222,15205087431826)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645)⟩,⟨powerIntervalFromScaled (6764917163300879/20000000000000000:ℚ) (2033362808512,2038204088180), powerIntervalFromScaled (514256544392023051/1000000000000000000:ℚ) (3763427048496,3768921826992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456)⟩,⟨powerIntervalFromScaled (14826532966922879/20000000000000000:ℚ) (6441414709628,6445645849776), powerIntervalFromScaled (929625600873123051/1000000000000000000:ℚ) (8983162115212,8984600367027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923)⟩,⟨powerIntervalFromScaled (22431362318906879/20000000000000000:ℚ) (11833376179070,11836354960602), powerIntervalFromScaled (1335670074919823051/1000000000000000000:ℚ) (15291043997639,15300756470970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (5753347330071963/15625000000000000:ℚ) (2303519607442,2308574120812), powerIntervalFromScaled (549641074381833171/1000000000000000000:ℚ) (4150024167342,4155476710995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266)⟩,⟨powerIntervalFromScaled (12183311178884463/15625000000000000:ℚ) (6937698301167,6941486213103), powerIntervalFromScaled (973622411171533171/1000000000000000000:ℚ) (9614797054213,9615360933789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959)⟩,⟨powerIntervalFromScaled (4616189808303147/3906250000000000:ℚ) (12776537284291,12781218886686), powerIntervalFromScaled (1402323844840833171/1000000000000000000:ℚ) (16423625310444,16435813000765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450)⟩,⟨powerIntervalFromScaled (397672924418013659/1000000000000000000:ℚ) (2579348779494,2584572092455), powerIntervalFromScaled (584538149864735229/1000000000000000000:ℚ) (4542922525030,4548277014280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043)⟩,⟨powerIntervalFromScaled (817647463251313659/1000000000000000000:ℚ) (7439047150506,7442333512637), powerIntervalFromScaled (1017153314824035229/1000000000000000000:ℚ) (10252694486953,10253077049421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408)⟩,⟨powerIntervalFromScaled (1242016169575313659/1000000000000000000:ℚ) (13743962011067,13750498625715), powerIntervalFromScaled (1469110974560535229/1000000000000000000:ℚ) (17583992977100,17598838022135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (213307931518037231/500000000000000000:ℚ) (2859864459527,2865214190464), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (427533450168937231/500000000000000000:ℚ) (7944658928422,7947388411883), powerIntervalFromScaled (1060210933394104643/1000000000000000000:ℚ) (10895767546274,10897165232450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (651189067000837231/500000000000000000:ℚ) (14735082154897,14743625040519), powerIntervalFromScaled (1536025893118604643/1000000000000000000:ℚ) (18771572569683,18789256139793)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725)⟩,⟨powerIntervalFromScaled (59668426565210311/200000000000000000:ℚ) (1690836917807,1695329496548), powerIntervalFromScaled (35781892223270399/62500000000000000:ℚ) (4406223462909,4411618055599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634), powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096)⟩,⟨powerIntervalFromScaled (72150775697790311/200000000000000000:ℚ) (2235264153531,2240269495761), powerIntervalFromScaled (39363833227857899/62500000000000000:ℚ) (5069360987932,5074505236438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934)⟩,⟨powerIntervalFromScaled (51103423941030311/200000000000000000:ℚ) (1346521933538,1350558693345), powerIntervalFromScaled (34369435121507899/62500000000000000:ℚ) (4153018976151,4158470976008)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758)⟩,⟨powerIntervalFromScaled (112919445945826073/250000000000000000:ℚ) (3110115304666,3115542958294), powerIntervalFromScaled (290871570164307383/500000000000000000:ℚ) (4511037824395,4516402223540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1973315087568,1988336619353)⟩,⟨powerIntervalFromScaled (128615415730951073/250000000000000000:ℚ) (3765633091460,3771127791621), powerIntervalFromScaled (321977524857207383/500000000000000000:ℚ) (5237407626093,5242467154767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934), powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767)⟩,⟨powerIntervalFromScaled (99123225620601073/250000000000000000:ℚ) (2568109561643,2573326891423), powerIntervalFromScaled (269502442994657383/500000000000000000:ℚ) (4032551161574,4038022467187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (30468153600178707/62500000000000000:ℚ) (3479135467071,3484623765605), powerIntervalFromScaled (611864144260612221/1000000000000000000:ℚ) (4858397380370,4863636180764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1973315087568,1988336619353), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (34328097289672457/62500000000000000:ℚ) (4145680915632,4151134242201), powerIntervalFromScaled (674508422178512221/1000000000000000000:ℚ) (5606602421960,5611447913533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (26149237745391207/62500000000000000:ℚ) (2779179403893,2784497170473), powerIntervalFromScaled (556742561368912221/1000000000000000000:ℚ) (4229055203449,4234492323015)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540)⟩,⟨powerIntervalFromScaled (21425196152741313/40000000000000000:ℚ) (3995501531183,4000977701426), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197)⟩,⟨powerIntervalFromScaled (23853703810113313/40000000000000000:ℚ) (4678372657250,4683681352834), powerIntervalFromScaled (329557208191712207/500000000000000000:ℚ) (5419583180341,5424541783992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100)⟩,⟨powerIntervalFromScaled (18359118154501313/40000000000000000:ℚ) (3184260906653,3189705758898), powerIntervalFromScaled (264179134085612207/500000000000000000:ℚ) (3916047899910,3921532767057)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540), powerIntervalFromScaled (62579248013/102789888000:ℚ) (3457698226268,3474899812878)⟩,⟨powerIntervalFromScaled (555659533268203277/1000000000000000000:ℚ) (4216971641868,4222411263519), powerIntervalFromScaled (7346550795191341/12500000000000000:ℚ) (4579353934389,4584696691916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2857581042448,2874356415056)⟩,⟨powerIntervalFromScaled (615713873050403277/1000000000000000000:ℚ) (4903382941882,4908602707182), powerIntervalFromScaled (8104766823847591/12500000000000000:ℚ) (5290394141648,5295425276628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4263634130143,4280652074186)⟩,⟨powerIntervalFromScaled (475084307137403277/1000000000000000000:ℚ) (3349807365167,3355281399200), powerIntervalFromScaled (6388360617127591/12500000000000000:ℚ) (3729196639868,3734692385771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (62579248013/102789888000:ℚ) (3457698226268,3474899812878), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (557976862309346037/1000000000000000000:ℚ) (4242840007431,4248274209725), powerIntervalFromScaled (589662906996089741/1000000000000000000:ℚ) (4601570360065,4606905750867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2857581042448,2874356415056), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142)⟩,⟨powerIntervalFromScaled (617282159031546037/1000000000000000000:ℚ) (4921746902064,4926958719527), powerIntervalFromScaled (649674625378089741/1000000000000000000:ℚ) (5305907929994,5310930601434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4263634130143,4280652074186), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531)⟩,⟨powerIntervalFromScaled (473378898692646037/1000000000000000000:ℚ) (3332152030871,3337623545529), powerIntervalFromScaled (509069316608589741/1000000000000000000:ℚ) (3707776129756,3713272242699)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3726838758652,3744067628598)⟩,⟨powerIntervalFromScaled (279715014778290123/500000000000000000:ℚ) (4259087490854,4264518168886), powerIntervalFromScaled (590735525699156561/1000000000000000000:ℚ) (4613875815832,4619207057340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3142371970546,3159416310578)⟩,⟨powerIntervalFromScaled (308947580679290123/500000000000000000:ℚ) (4928930857333,4934139537768), powerIntervalFromScaled (650010531785856561/1000000000000000000:ℚ) (5309939735096,5314960195899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4614565416069,4631272008225)⟩,⟨powerIntervalFromScaled (235354795796940123/500000000000000000:ℚ) (3304577802405,3310045102572), powerIntervalFromScaled (506102884900056561/1000000000000000000:ℚ) (3676070193068,3681566509861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3726838758652,3744067628598), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (112004230974245359/200000000000000000:ℚ) (4265702383011,4271131599679), powerIntervalFromScaled (590944294856735819/1000000000000000000:ℚ) (4616272108780,4621602536577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3142371970546,3159416310578), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284)⟩,⟨powerIntervalFromScaled (123510916024445359/200000000000000000:ℚ) (4924939071969,4930149497433), powerIntervalFromScaled (649390973667335819/1000000000000000000:ℚ) (5302504087702,5307528621910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4614565416069,4631272008225), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958)⟩,⟨powerIntervalFromScaled (93415647010965359/200000000000000000:ℚ) (3267183254877,3272644290163), powerIntervalFromScaled (502171629115035819/1000000000000000000:ℚ) (3634186274319,3639682233927)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723)⟩,⟨powerIntervalFromScaled (279876226505662803/500000000000000000:ℚ) (4262695111753,4268124994688), powerIntervalFromScaled (590291697946900487/1000000000000000000:ℚ) (4608782795737,4614115760517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996)⟩,⟨powerIntervalFromScaled (308131110242012803/500000000000000000:ℚ) (4909801362750,4915018361834), powerIntervalFromScaled (647817979356500487/1000000000000000000:ℚ) (5283640706919,5288675505036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777)⟩,⟨powerIntervalFromScaled (231243388952962803/500000000000000000:ℚ) (3220097008987,3225549245765), powerIntervalFromScaled (497277737747900487/1000000000000000000:ℚ) (3582261132852,3587755648152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (139656559851608271/250000000000000000:ℚ) (4250098071083,4255530710477), powerIntervalFromScaled (588780333645327763/1000000000000000000:ℚ) (4591453047996,4596791813486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790)⟩,⟨powerIntervalFromScaled (153504999495133271/250000000000000000:ℚ) (4883573041490,4888801265337), powerIntervalFromScaled (645293703296727763/1000000000000000000:ℚ) (5253414464466,5258465499565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606)⟩,⟨powerIntervalFromScaled (114234318549733271/250000000000000000:ℚ) (3163478180012,3168918474210), powerIntervalFromScaled (491423519575527763/1000000000000000000:ℚ) (3520461270434,3525952600761)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409)⟩,⟨powerIntervalFromScaled (278322468314228549/500000000000000000:ℚ) (4227965531728,4233402879044), powerIntervalFromScaled (23456516941130557/40000000000000000:ℚ) (4564349591254,4569697233100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173)⟩,⟨powerIntervalFromScaled (305414972276028549/500000000000000000:ℚ) (4846334951261,4851578750278), powerIntervalFromScaled (25672817329590557/40000000000000000:ℚ) (5211915436223,5216988340815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542)⟩,⟨powerIntervalFromScaled (225215944757578549/500000000000000000:ℚ) (3097516995951,3102941466663), powerIntervalFromScaled (19384456447042557/40000000000000000:ℚ) (3448983511155,3454469135684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (276905540830685329/500000000000000000:ℚ) (4196373632024,4201817399586), powerIntervalFromScaled (1166384641525299/2000000000000000:ℚ) (4527560720345,4532920025945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751)⟩,⟨powerIntervalFromScaled (303347107700635329/500000000000000000:ℚ) (4798193597176,4803456898435), powerIntervalFromScaled (1274801196932099/2000000000000000:ℚ) (5159259042222,5164358985873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936)⟩,⟨powerIntervalFromScaled (221486454041385329/500000000000000000:ℚ) (3022435599936,3027839503918), powerIntervalFromScaled (953687970893499/2000000000000000:ℚ) (3368055746873,3373532238895)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579)⟩,⟨powerIntervalFromScaled (137531833525842389/250000000000000000:ℚ) (4155420449437,4160872010905), powerIntervalFromScaled (11582430398966439/20000000000000000:ℚ) (4481196389463,4486569758778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4083813564270,4100939443528)⟩,⟨powerIntervalFromScaled (150403774202117389/250000000000000000:ℚ) (4739281374197,4744567559488), powerIntervalFromScaled (12640735583724439/20000000000000000:ℚ) (5095586277606,5100717845292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5756588591407,5771463003282)⟩,⟨powerIntervalFromScaled (108640685208267389/250000000000000000:ℚ) (2938489057124,2943866664314), powerIntervalFromScaled (9362479225632439/20000000000000000:ℚ) (3277937865576,3283400767781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (545596485453667501/1000000000000000000:ℚ) (4105226154314,4110686446054), powerIntervalFromScaled (574203668317639759/1000000000000000000:ℚ) (4425388379905,4430777727247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4083813564270,4100939443528), powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844)⟩,⟨powerIntervalFromScaled (595595015057167501/1000000000000000000:ℚ) (4669756896020,4675068680580), powerIntervalFromScaled (625731717329039759/1000000000000000000:ℚ) (5021064038677,5026231109894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5756588591407,5771463003282), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914)⟩,⟨powerIntervalFromScaled (425203934550167501/1000000000000000000:ℚ) (2845966592506,2851311062716), powerIntervalFromScaled (458454214615339759/1000000000000000000:ℚ) (3178922885352,3184366586252)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (524207044677610653/1000000000000000000:ℚ) (3870918714141,3876407452544), powerIntervalFromScaled (288801746887174833/500000000000000000:ℚ) (4463945923440,4469324342995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555)⟩,⟨powerIntervalFromScaled (570944099506510653/1000000000000000000:ℚ) (4388521988742,4393921315728), powerIntervalFromScaled (313824872096774833/500000000000000000:ℚ) (5043696887538,5048853349517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622)⟩,⟨powerIntervalFromScaled (393853004799810653/1000000000000000000:ℚ) (2543022496946,2548226206151), powerIntervalFromScaled (228499603157274833/500000000000000000:ℚ) (3164108270210,3169548705589)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (127598148243064921/250000000000000000:ℚ) (3721947657495,3727443548225), powerIntervalFromScaled (562443049448734721/1000000000000000000:ℚ) (4292838419399,4298261481186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (609240392506834721/1000000000000000000:ℚ) (4827813837661,4833065224505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622), powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780)⟩,⟨powerIntervalFromScaled (92417017240739921/250000000000000000:ℚ) (2316897099497,2321960893003), powerIntervalFromScaled (431819230626734721/1000000000000000000:ℚ) (2911268432479,2916636748541)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (96208748719373941/250000000000000000:ℚ) (2457920190936,2463074919132), powerIntervalFromScaled (143605175204327397/250000000000000000:ℚ) (4427846558676,4433235224251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284)⟩,⟨powerIntervalFromScaled (102379567545048941/250000000000000000:ℚ) (2693034760316,2698314534844), powerIntervalFromScaled (154396556463852397/250000000000000000:ℚ) (4925309932517,4930520196061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8697623960916,8703296954173)⟩,⟨powerIntervalFromScaled (49625696522823941/250000000000000000:ℚ) (929136599353,932438423064), powerIntervalFromScaled (108340622953652397/250000000000000000:ℚ) (2926570439683,2931944025283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (234831960751362769/500000000000000000:ℚ) (3293795891654,3299261450621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8697623960916,8703296954173), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (128963801954312769/500000000000000000:ℚ) (1365229682656,1369294320064)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4575933574629/10000000000000:ℚ) (3170155132207,3175596912953)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249457519365334721/1000000000000000000:ℚ) (1299859496103,1303825015713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281)⟩,⟨powerIntervalFromScaled (9831859907478549/500000000000000000:ℚ) (31086351351,31355460993), powerIntervalFromScaled (363159812286834721/1000000000000000000:ℚ) (2257204567885,2262226051064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629), powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933)⟩,⟨powerIntervalFromScaled (157293339495128549/500000000000000000:ℚ) (1827837849463,1832481284176), powerIntervalFromScaled (689056435052034721/1000000000000000000:ℚ) (5785195983096,5789924764547)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520)⟩,⟨powerIntervalFromScaled (55615248682390123/500000000000000000:ℚ) (396681240610,398597071012), powerIntervalFromScaled (284227545903027763/1000000000000000000:ℚ) (1574604206010,1578955828789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16845856585437,16887153341751)⟩,⟨powerIntervalFromScaled (112095092163290123/500000000000000000:ℚ) (1111070855007,1114721568690), powerIntervalFromScaled (422790771726127763/1000000000000000000:ℚ) (2822263536961,2827598800781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203)⟩,⟨powerIntervalFromScaled (273876207852240123/500000000000000000:ℚ) (4129085984084,4134542239445), powerIntervalFromScaled (763354467771327763/1000000000000000000:ℚ) (6724626288127,6728611210989)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999)⟩,⟨powerIntervalFromScaled (194749574099303277/1000000000000000000:ℚ) (903436050140,906684512123), powerIntervalFromScaled (289455747022789741/1000000000000000000:ℚ) (1617349415569,1621754318409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16845856585437,16887153341751), powerIntervalFromScaled (6695239603/5139494400:ℚ) (17563917867354,17610425719286)⟩,⟨powerIntervalFromScaled (332355173099703277/1000000000000000000:ℚ) (1981539120932,1986333570866), powerIntervalFromScaled (441095301551489741/1000000000000000000:ℚ) (3003628728581,3009027047329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21016282471752,21089692326015)⟩,⟨powerIntervalFromScaled (670348967864803277/1000000000000000000:ℚ) (5555870226031,5560747334441), powerIntervalFromScaled (789021962224389741/1000000000000000000:ℚ) (7059502746133,7063173630673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (8820343229481313/40000000000000000:ℚ) (1084362654944,1087965132566), powerIntervalFromScaled (159651845691712207/500000000000000000:ℚ) (1868253634165,1872938586578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6695239603/5139494400:ℚ) (17563917867354,17610425719286), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (14842885588317313/40000000000000000:ℚ) (2329840110319,2334912772715), powerIntervalFromScaled (242226098589612207/500000000000000000:ℚ) (3447318527541,3452803992977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21016282471752,21089692326015), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (28652344005909313/40000000000000000:ℚ) (6124520237889,6129004812251), powerIntervalFromScaled (419880510226412207/500000000000000000:ℚ) (7736562974087,7739527644740)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071)⟩,⟨powerIntervalFromScaled (245012337119277249/1000000000000000000:ℚ) (1265965101297,1269877308306), powerIntervalFromScaled (347923733542412221/1000000000000000000:ℚ) (2119426465986,2124341178995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19047842909814,19105553798370)⟩,⟨powerIntervalFromScaled (408959061885777249/1000000000000000000:ℚ) (2687632596519,2692909852756), powerIntervalFromScaled (527015310772312221/1000000000000000000:ℚ) (3901429927453,3906916134000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275)⟩,⟨powerIntervalFromScaled (761455721907777249/1000000000000000000:ℚ) (6700061121679,6704068116561), powerIntervalFromScaled (889725192562812221/1000000000000000000:ℚ) (8422332078477,8424491294010)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259)⟩,⟨powerIntervalFromScaled (143763454278339559/500000000000000000:ℚ) (1601536877135,1605922269539), powerIntervalFromScaled (171869957827648657/500000000000000000:ℚ) (2082080687149,2086964189167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19047842909814,19105553798370), powerIntervalFromScaled (14040131143/10278988800:ℚ) (19428811885315,19489488940560)⟩,⟨powerIntervalFromScaled (232641686028789559/500000000000000000:ℚ) (3248750608044,3254208320524), powerIntervalFromScaled (264983141842698657/500000000000000000:ℚ) (3933573966042,3939057119980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23063004161404,23153662994567)⟩,⟨powerIntervalFromScaled (412528743255189559/500000000000000000:ℚ) (7538326054956,7541507009336), powerIntervalFromScaled (448191844543048657/500000000000000000:ℚ) (8515117267801,8517160953102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (18704745492372457/62500000000000000:ℚ) (1698619473359,1703121053989), powerIntervalFromScaled (348295569586073/976562500000000:ℚ) (2198040328937,2203017548921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14040131143/10278988800:ℚ) (19428811885315,19489488940560), powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656)⟩,⟨powerIntervalFromScaled (30256102840622457/62500000000000000:ℚ) (3443611718630,3449096825559), powerIntervalFromScaled (4297850786097959/7812500000000000:ℚ) (4155393438210,4160845004620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23063004161404,23153662994567), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326)⟩,⟨powerIntervalFromScaled (52969804566178707/62500000000000000:ℚ) (7841789600511,7844636374850), powerIntervalFromScaled (14378975701367793/15625000000000000:ℚ) (8850407900737,8852021653714)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921)⟩,⟨powerIntervalFromScaled (310703390989735683/1000000000000000000:ℚ) (1794778170409,1799386652310), powerIntervalFromScaled (184625318107257383/500000000000000000:ℚ) (2313053563963,2318114703003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20202769097199,20269580200373)⟩,⟨powerIntervalFromScaled (502697506427735683/1000000000000000000:ℚ) (3639780125479,3645276174308), powerIntervalFromScaled (285037000329857383/500000000000000000:ℚ) (4378697666855,4384099575417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23909989711865,24008042834262)⟩,⟨powerIntervalFromScaled (869766060481935683/1000000000000000000:ℚ) (8146159441423,8148653442907), powerIntervalFromScaled (471960132024307383/500000000000000000:ℚ) (9186875890286,9188039158874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (32180741993960681/100000000000000000:ℚ) (1889820221281,1894526791806), powerIntervalFromScaled (381525738934664557/1000000000000000000:ℚ) (2426923921579,2432059724048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20202769097199,20269580200373), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147)⟩,⟨powerIntervalFromScaled (52108124055100681/100000000000000000:ℚ) (3837047659334,3842538787776), powerIntervalFromScaled (589811665742064557/1000000000000000000:ℚ) (4603276345101,4608611163590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23909989711865,24008042834262), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504)⟩,⟨powerIntervalFromScaled (89180330201760681/100000000000000000:ℚ) (8451255360835,8453378725653), powerIntervalFromScaled (967379194077764557/1000000000000000000:ℚ) (9524334723565,9525027723966)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425)⟩,⟨powerIntervalFromScaled (332586185524898723/1000000000000000000:ℚ) (1983563403466,1988359720285), powerIntervalFromScaled (393477931016209283/1000000000000000000:ℚ) (2539464542615,2544666290243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20992783792027,21066000919834)⟩,⟨powerIntervalFromScaled (539247180581098723/1000000000000000000:ℚ) (4035215205982,4040686142168), powerIntervalFromScaled (609336031357109283/1000000000000000000:ℚ) (4828927559945,4834178493506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152)⟩,⟨powerIntervalFromScaled (913626898633598723/1000000000000000000:ℚ) (8756902413956,8758638001771), powerIntervalFromScaled (990629336588909283/1000000000000000000:ℚ) (9862603042278,9862806753902)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529)⟩,⟨powerIntervalFromScaled (353993283006891783/1000000000000000000:ℚ) (2173980252530,2178938795205), powerIntervalFromScaled (12146606461311911/31250000000000000:ℚ) (2494199580715,2499375719226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20992783792027,21066000919834), powerIntervalFromScaled (146248178863/102789888000:ℚ) (21192800871159,21267662422732)⟩,⟨powerIntervalFromScaled (568149082224391783/1000000000000000000:ℚ) (4356988347217,4362395843646), powerIntervalFromScaled (9505886759098143/15625000000000000:ℚ) (4817760397585,4823015858802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152), powerIntervalFromScaled (158018406767/102789888000:ℚ) (24991540014647,25099241174965)⟩,⟨powerIntervalFromScaled (946190574758291783/1000000000000000000:ℚ) (9219364236211,9220483023781), powerIntervalFromScaled (30985457118924411/31250000000000000:ℚ) (9875850317195,9876034511410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (89812949950476073/250000000000000000:ℚ) (2221601021580,2226596149851), powerIntervalFromScaled (98576913502685063/250000000000000000:ℚ) (2547337437916,2552543516064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146248178863/102789888000:ℚ) (21192800871159,21267662422732), powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385)⟩,⟨powerIntervalFromScaled (144298852993751073/250000000000000000:ℚ) (4459312211504,4464691970686), powerIntervalFromScaled (154461928333160063/250000000000000000:ℚ) (4928374680384,4933583604244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (24991540014647,25099241174965), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819)⟩,⟨powerIntervalFromScaled (239267331580951073/250000000000000000:ℚ) (9375547441652,9376450020867), powerIntervalFromScaled (250717818519010063/250000000000000000:ℚ) (10042158158149,10042221324672)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455)⟩,⟨powerIntervalFromScaled (364428158163825499/1000000000000000000:ℚ) (2268798513552,2273828397203), powerIntervalFromScaled (24990119476251649/62500000000000000:ℚ) (2600048330313,2605282471451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21595855200536,21674057490285)⟩,⟨powerIntervalFromScaled (586186550215425499/1000000000000000000:ℚ) (4561760627508,4567109104691), powerIntervalFromScaled (39204010875189149/62500000000000000:ℚ) (5039144521565,5044303129681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25431273281770,25542961067363)⟩,⟨powerIntervalFromScaled (967893904350925499/1000000000000000000:ℚ) (9531782381335,9532464799593), powerIntervalFromScaled (63384658231926649/62500000000000000:ℚ) (10208373123522,10208687905400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073)⟩,⟨powerIntervalFromScaled (73904428915493157/200000000000000000:ℚ) (2315553260727,2320616127220), powerIntervalFromScaled (25330871551494103/62500000000000000:ℚ) (2652312118406,2657572508357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21595855200536,21674057490285), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21798893608810,21878792323511)⟩,⟨powerIntervalFromScaled (119024460614393157/200000000000000000:ℚ) (4664311573177,4669625297796), powerIntervalFromScaled (39789120079231603/62500000000000000:ℚ) (5150047413468,5155152005105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25431273281770,25542961067363), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155)⟩,⟨powerIntervalFromScaled (195732822239073157/200000000000000000:ℚ) (9688048871732,9688507265509), powerIntervalFromScaled (64086511458256603/62500000000000000:ℚ) (10374658665141,10375229224590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265)⟩,⟨powerIntervalFromScaled (93633387021441929/250000000000000000:ℚ) (2361846281207,2366940415070), powerIntervalFromScaled (51332940208925069/125000000000000000:ℚ) (2704109133292,2709394019722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21798893608810,21878792323511), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22002940281132,22084552864750)⟩,⟨powerIntervalFromScaled (151000619784816929/250000000000000000:ℚ) (4766943436888,4772219012329), powerIntervalFromScaled (80741593064987569/125000000000000000:ℚ) (5261061247653,5266108199503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25875077718841,25990825562682)⟩,⟨powerIntervalFromScaled (247344937927866929/250000000000000000:ℚ) (9844326997262,9844557591709), powerIntervalFromScaled (129570001789137569/125000000000000000:ℚ) (10540994306203,10541824713409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (94865540057318119/250000000000000000:ℚ) (2407659063857,2412782806044), powerIntervalFromScaled (103987603240032153/250000000000000000:ℚ) (2755420162678,2760727854438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22002940281132,22084552864750), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317)⟩,⟨powerIntervalFromScaled (153206722355268119/250000000000000000:ℚ) (4869635002999,4874869106350), powerIntervalFromScaled (163796108951532153/250000000000000000:ℚ) (5372164301275,5377150067211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25875077718841,25990825562682), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368)⟩,⟨powerIntervalFromScaled (250010158297993119/250000000000000000:ℚ) (10000596212307,10000597103776), powerIntervalFromScaled (261920453177807153/250000000000000000:ℚ) (10707359829128,10708454062627)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265)⟩,⟨powerIntervalFromScaled (384307774988779987/1000000000000000000:ℚ) (2452973554228,2458125301452), powerIntervalFromScaled (421154392171909101/1000000000000000000:ℚ) (2806226437758,2811555304205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22414060709745,22499153582172)⟩,⟨powerIntervalFromScaled (621595347273379987/1000000000000000000:ℚ) (4972365438240,4977554820026), powerIntervalFromScaled (664380789762609101/1000000000000000000:ℚ) (5483335224226,5488256335042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26322957626941,26442839376597)⟩,⟨powerIntervalFromScaled (1010646565310979987/1000000000000000000:ℚ) (10156603816228,10156839792332), powerIntervalFromScaled (1058749369205109101/1000000000000000000:ℚ) (10873735269496,10875097216562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (24316886795546843/62500000000000000:ℚ) (2497772141370,2502950345408), powerIntervalFromScaled (85255047082212697/200000000000000000:ℚ) (2856509620911,2861858091203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22414060709745,22499153582172), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939)⟩,⟨powerIntervalFromScaled (39394229271790593/62500000000000000:ℚ) (5075114278873,5080255762765), powerIntervalFromScaled (134704320710892697/200000000000000000:ℚ) (5594553026999,5599406090133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26322957626941,26442839376597), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722)⟩,⟨powerIntervalFromScaled (63824835004265593/62500000000000000:ℚ) (10312561341211,10313035913240), powerIntervalFromScaled (213952495406552697/200000000000000000:ℚ) (11040100910218,11041734367252)⟩⟩])

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203)⟩,⟨powerIntervalFromScaled (393749200143944877/1000000000000000000:ℚ) (2542037645482,2547240812462), powerIntervalFromScaled (431312721344520163/1000000000000000000:ℚ) (2906251794139,2911618356513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22829221048395,22917864640927)⟩,⟨powerIntervalFromScaled (638963670543644877/1000000000000000000:ℚ) (5177861418584,5182951901104), powerIntervalFromScaled (682606676816920163/1000000000000000000:ℚ) (5705797069213,5710578768454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087)⟩,⟨powerIntervalFromScaled (1031692831735844877/1000000000000000000:ℚ) (10468449968108,10469166560335), powerIntervalFromScaled (1080720931932920163/1000000000000000000:ℚ) (11206437275952,11208345948883)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (175/256:ℚ) (4430654633788,4447540562062)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20421335102137,20489904109105)⟩,⟨powerIntervalFromScaled (202234419728215161/500000000000000000:ℚ) (2644381245497,2649637752030), powerIntervalFromScaled (106937478123346301/250000000000000000:ℚ) (2871042764869,2876396653888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22829221048395,22917864640927), powerIntervalFromScaled (20236029377/13705318400:ℚ) (22933642900346,23023185228660)⟩,⟨powerIntervalFromScaled (326843701598165161/500000000000000000:ℚ) (5354136257104,5359132186233), powerIntervalFromScaled (170269506112221301/250000000000000000:ℚ) (5687030244270,5691824211215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087), powerIntervalFromScaled (327080896463/205579776000:ℚ) (26888545146843,27013698754419)⟩,⟨powerIntervalFromScaled (524128513027865161/500000000000000000:ℚ) (10715986704465,10717094724755), powerIntervalFromScaled (270032344256196301/250000000000000000:ℚ) (11197437962326,11199331650112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4430654633788,4447540562062), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20421335102137,20489904109105), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (406774579320505591/1000000000000000000:ℚ) (2666562915251,2671830194286), powerIntervalFromScaled (107544159290740257/250000000000000000:ℚ) (2895009693227,2900372278651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20236029377/13705318400:ℚ) (22933642900346,23023185228660), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148)⟩,⟨powerIntervalFromScaled (658005359141405591/1000000000000000000:ℚ) (5406187889556,5411154229215), powerIntervalFromScaled (171386454404290257/250000000000000000:ℚ) (5741935502439,5746693319161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (26888545146843,27013698754419), powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035)⟩,⟨powerIntervalFromScaled (1053495583791105591/1000000000000000000:ℚ) (10794654746018,10795888966175), powerIntervalFromScaled (271383634526465257/250000000000000000:ℚ) (11279752100161,11281783255254)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (177/256:ℚ) (4539722058187,4556505839984)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20590489591769,20660426696775)⟩,⟨powerIntervalFromScaled (25566210892671519/62500000000000000:ℚ) (2688601397145,2693879106193), powerIntervalFromScaled (432582381746808923/1000000000000000000:ℚ) (2918832155707,2924203091455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148), powerIntervalFromScaled (304839744529/205579776000:ℚ) (23143245218369,23234598332412)⟩,⟨powerIntervalFromScaled (41394322059690269/62500000000000000:ℚ) (5458228624097,5463164632931), powerIntervalFromScaled (689999545310508923/1000000000000000000:ℚ) (5796835366243,5801556253107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27116566897632,27243861916167)⟩,⟨powerIntervalFromScaled (66170014131727769/62500000000000000:ℚ) (10873296097761,10874657333115), powerIntervalFromScaled (1090925903686008923/1000000000000000000:ℚ) (11362047164657,11364216654536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4539722058187,4556505839984), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20590489591769,20660426696775), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593)⟩,⟨powerIntervalFromScaled (411323199940538863/1000000000000000000:ℚ) (2710494688844,2715782492021), powerIntervalFromScaled (434967119579610197/1000000000000000000:ℚ) (2942508070820,2947887017817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304839744529/205579776000:ℚ) (23143245218369,23234598332412), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23248425824881,23340691002332)⟩,⟨powerIntervalFromScaled (666598762600538863/1000000000000000000:ℚ) (5510256069695,5515161015398), powerIntervalFromScaled (694439183453510197/1000000000000000000:ℚ) (5851727382804,5856410569535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27116566897632,27243861916167), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926)⟩,⟨powerIntervalFromScaled (1063930930526838863/1000000000000000000:ℚ) (10951908488458,10953397543563), powerIntervalFromScaled (1096303449212910197/1000000000000000000:ℚ) (11444320814401,11446629495445)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (179/256:ℚ) (4650203519643,4666871359306)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20760384534988,20831702346957)⟩,⟨powerIntervalFromScaled (206783016012960843/500000000000000000:ℚ) (2732240812281,2737538380255), powerIntervalFromScaled (87466164828495599/200000000000000000:ℚ) (2966035381114,2971422007242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23248425824881,23340691002332), powerIntervalFromScaled (306139048403/205579776000:ℚ) (23353859489803,23447041186645)⟩,⟨powerIntervalFromScaled (335437083085260843/500000000000000000:ℚ) (5562267855043,5567141014338), powerIntervalFromScaled (139772941622255599/200000000000000000:ℚ) (5906609118795,5911253844457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27345610435078,27475065608299)⟩,⟨powerIntervalFromScaled (534563837350660843/500000000000000000:ℚ) (11030489660822,11032107329491), powerIntervalFromScaled (220333430055335599/200000000000000000:ℚ) (11526570721917,11529019439430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4650203519643,4666871359306), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20760384534988,20831702346957), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (51973480800509209/125000000000000000:ℚ) (2753837813365,2759144823310), powerIntervalFromScaled (439673469061378533/1000000000000000000:ℚ) (2989412052897,2994806032944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306139048403/205579776000:ℚ) (23353859489803,23447041186645), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950)⟩,⟨powerIntervalFromScaled (84391917735696709/125000000000000000:ℚ) (5614261628272,5619102286887), powerIntervalFromScaled (703276095488378533/1000000000000000000:ℚ) (5961478160160,5966083673134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27345610435078,27475065608299), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152)⟩,⟨powerIntervalFromScaled (134288804551634209/125000000000000000:ℚ) (11109037371366,11110784436694), powerIntervalFromScaled (1107016982608578533/1000000000000000000:ℚ) (11608794573521,11611384161760)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (181/256:ℚ) (4762101244299,4778639166879)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (34211119339/24185856000:ℚ) (20931020303242,21003731466493)⟩,⟨powerIntervalFromScaled (417988619072122049/1000000000000000000:ℚ) (2775283761707,2780599897250), powerIntervalFromScaled (220997514052763397/500000000000000000:ℚ) (3012636075967,3018037091577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950), powerIntervalFromScaled (102479450759/68526592000:ℚ) (23565486274327,23660514404705)⟩,⟨powerIntervalFromScaled (679382268093222049/1000000000000000000:ℚ) (5666235056669,5671042509312), powerIntervalFromScaled (353836660963363397/500000000000000000:ℚ) (6016332111825,6020897669790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27575676283859,27707310406229)⟩,⟨powerIntervalFromScaled (1079479193573222049/1000000000000000000:ℚ) (11187549390275,11189426624665), powerIntervalFromScaled (556176461039563397/500000000000000000:ℚ) (11690990069176,11693721351374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4762101244299,4778639166879), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (20931020303242,21003731466493), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038)⟩,⟨powerIntervalFromScaled (16806733046282889/40000000000000000:ℚ) (2796576750347,2801901701517), powerIntervalFromScaled (444295475185446069/1000000000000000000:ℚ) (3035705463343,3041113202967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102479450759/68526592000:ℚ) (23565486274327,23660514404705), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23671679533334,23767637591229)⟩,⟨powerIntervalFromScaled (27344596930622889/40000000000000000:ℚ) (5718185826385,5722959376726), powerIntervalFromScaled (712056363904546069/1000000000000000000:ℚ) (6071168597441,6075693467347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27575676283859,27707310406229), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152)⟩,⟨powerIntervalFromScaled (43385356968750889/40000000000000000:ℚ) (11266023501233,11268031666429), powerIntervalFromScaled (1117674944696846069/1000000000000000000:ℚ) (11773154922352,11776028710747)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (183/256:ℚ) (4875417437008,4891811289751)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21102397266740,21176514460879)⟩,⟨powerIntervalFromScaled (422326943915669481/1000000000000000000:ℚ) (2817714895497,2823048358676), powerIntervalFromScaled (111643696088037721/250000000000000000:ℚ) (3058618251023,3064032409864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23671679533334,23767637591229), powerIntervalFromScaled (308737656151/205579776000:ℚ) (23778126129561,23875018597703)⟩,⟨powerIntervalFromScaled (687833285999469481/1000000000000000000:ℚ) (5770111642191,5774850602834), powerIntervalFromScaled (179106299508637721/250000000000000000:ℚ) (6125985259111,6130468717161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152), powerIntervalFromScaled (110759370653/68526592000:ℚ) (27806764966854,27940596883423)⟩,⟨powerIntervalFromScaled (1089774606512969481/1000000000000000000:ℚ) (11344457501314,11346597348424), powerIntervalFromScaled (280745756651637721/250000000000000000:ℚ) (11855286859888,11858303955748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4875417437008,4891811289751), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21102397266740,21176514460879), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (212232224365765411/500000000000000000:ℚ) (2838696336280,2844038014147), powerIntervalFromScaled (28052058112215303/62500000000000000:ℚ) (3081372497729,3086792777692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (23778126129561,23875018597703), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170)⟩,⟨powerIntervalFromScaled (346018667506815411/500000000000000000:ℚ) (5822010227187,5826713919651), powerIntervalFromScaled (45048737566440303/62500000000000000:ℚ) (6180779757140,6185221088765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (27806764966854,27940596883423), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424)⟩,⟨powerIntervalFromScaled (547450609371465411/500000000000000000:ℚ) (11422849200824,11425121470349), powerIntervalFromScaled (70517321505527803/62500000000000000:ℚ) (11937383621862,11940544815513)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (185/256:ℚ) (4990154281766,5006389735575)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21274515794455,21350051734278)⟩,⟨powerIntervalFromScaled (17063232684589713/40000000000000000:ℚ) (2859519234485,2864868835969), powerIntervalFromScaled (56383735730231563/125000000000000000:ℚ) (3103966284662,3109392394303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170), powerIntervalFromScaled (12401478401/8223191040:ℚ) (23991779611074,24090554374534)⟩,⟨powerIntervalFromScaled (27849081965913713/40000000000000000:ℚ) (5873879322558,5878547077250), powerIntervalFromScaled (90640018733431563/125000000000000000:ℚ) (6235549769775,6239948269612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28038877005164,28174925611415)⟩,⟨powerIntervalFromScaled (44000549572737713/40000000000000000:ℚ) (11501196423173,11503601845038), powerIntervalFromScaled (141694659194444063/125000000000000000:ℚ) (12019442961444,12022749032293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4990154281766,5006389735575), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21274515794455,21350051734278), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545)⟩,⟨powerIntervalFromScaled (21433801285011059/50000000000000000:ℚ) (2880181774330,2885539014551), powerIntervalFromScaled (226642813477014973/500000000000000000:ℚ) (3126397715280,3131829369751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (23991779611074,24090554374534), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24098986634746,24198709296564)⟩,⟨powerIntervalFromScaled (35020120368106059/50000000000000000:ℚ) (5925716687330,5930347843521), powerIntervalFromScaled (364723110727964973/500000000000000000:ℚ) (6290292992969,6294647964839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28038877005164,28174925611415), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539)⟩,⟨powerIntervalFromScaled (55255607338556059/50000000000000000:ℚ) (11579497004751,11582036298327), powerIntervalFromScaled (569411695776714973/500000000000000000:ℚ) (12101462644782,12104914361347)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (187/256:ℚ) (5106313942140,5122376493005)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21447376254136,21524343689525)⟩,⟨powerIntervalFromScaled (86150010249323831/200000000000000000:ℚ) (2900682162226,2906046762447), powerIntervalFromScaled (91096025545732103/200000000000000000:ℚ) (3148664915063,3154101836058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24098986634746,24198709296564), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24206447272409,24307122341892)⟩,⟨powerIntervalFromScaled (140912677746983831/200000000000000000:ℚ) (5977520098112,5982114003914), powerIntervalFromScaled (146751598593072103/200000000000000000:ℚ) (6345007140139,6349317897022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28272012918115,28410297159818)⟩,⟨powerIntervalFromScaled (222039283950463831/200000000000000000:ℚ) (11657748794779,11660422668917), powerIntervalFromScaled (228815094951592103/200000000000000000:ℚ) (12183440450861,12187038570798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5106313942140,5122376493005), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21447376254136,21524343689525), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (216401435317349953/500000000000000000:ℚ) (2921018626552,2926390314124), powerIntervalFromScaled (22882668144775717/50000000000000000:ℚ) (3170766031295,3176207947002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24206447272409,24307122341892), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014)⟩,⟨powerIntervalFromScaled (354354986230999953/500000000000000000:ℚ) (6029287348868,6033843361210), powerIntervalFromScaled (36902772083010717/50000000000000000:ℚ) (6399689941934,6403955805945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28272012918115,28410297159818), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158)⟩,⟨powerIntervalFromScaled (557633268516299953/500000000000000000:ℚ) (11735949655204,11738758808259), powerIntervalFromScaled (57465674998730717/50000000000000000:ℚ) (12265374171389,12269119441517)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (189/256:ℚ) (5223898561672,5239773532078)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21620979012317,21699390728139)⟩,⟨powerIntervalFromScaled (217417230433198009/500000000000000000:ℚ) (2941189417437,2946567925742), powerIntervalFromScaled (459805307315982341/1000000000000000000:ℚ) (3192699232855,3198145877894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24422129665091,24524723104290)⟩,⟨powerIntervalFromScaled (356421068927498009/500000000000000000:ℚ) (6081016250678,6085533735280), powerIntervalFromScaled (742338544931082341/1000000000000000000:ℚ) (6454339146006,6458559448374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28506173223280,28646712096344)⟩,⟨powerIntervalFromScaled (560161238750098009/500000000000000000:ℚ) (11814097460560,11817042580421), powerIntervalFromScaled (1154537444136482341/1000000000000000000:ℚ) (12347261610665,12351154766992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5223898561672,5239773532078), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21620979012317,21699390728139), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826)⟩,⟨powerIntervalFromScaled (436844799063356277/1000000000000000000:ℚ) (2961192806543,2966577874944), powerIntervalFromScaled (57741991997676279/125000000000000000:ℚ) (3214462709999,3219913825376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24422129665091,24524723104290), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24530351557492,24633910971947)⟩,⟨powerIntervalFromScaled (716959864340756277/1000000000000000000:ℚ) (6132704631520,6137182962866), powerIntervalFromScaled (93325910036688779/125000000000000000:ℚ) (6508952516792,6513126597832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28506173223280,28646712096344), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044)⟩,⟨powerIntervalFromScaled (1125364220159656277/1000000000000000000:ℚ) (11892190097851,11895271861970), powerIntervalFromScaled (144968410537901279/125000000000000000:ℚ) (12429100585458,12433142353214)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (191/256:ℚ) (5342910264276,5358582804583)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21795324434323,21875193250333)⟩,⟨powerIntervalFromScaled (438833862465579673/1000000000000000000:ℚ) (2981027086859,2986418460643), powerIntervalFromScaled (464045224012270831/1000000000000000000:ℚ) (3236054674168,3241510007214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24530351557492,24633910971947), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24638827338648,24743357264074)⟩,⟨powerIntervalFromScaled (721063131459179673/1000000000000000000:ℚ) (6184350336033,6188788897350), powerIntervalFromScaled (750861625386370831/1000000000000000000:ℚ) (6563527835294,6567655044384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044), powerIntervalFromScaled (67495065491/41115955200:ℚ) (28741358436487,28884170986810)⟩,⟨powerIntervalFromScaled (1130391744130679673/1000000000000000000:ℚ) (11970225466427,11973444541846), powerIntervalFromScaled (1164942997659970831/1000000000000000000:ℚ) (12510888924900,12515080018556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5342910264276,5358582804583), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21795324434323,21875193250333), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (88160325686170311/200000000000000000:ℚ) (3000690572503,3006088002827), powerIntervalFromScaled (116533286664039939/250000000000000000:ℚ) (3257473357785,3262932662103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24638827338648,24743357264074), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631)⟩,⟨powerIntervalFromScaled (145030383772670311/200000000000000000:ℚ) (6235951225324,6240349408554), powerIntervalFromScaled (188775389492739939/250000000000000000:ℚ) (6618062898869,6622142594427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (28741358436487,28884170986810), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075)⟩,⟨powerIntervalFromScaled (227081005729450311/200000000000000000:ℚ) (12048201477874,12051558521253), powerIntervalFromScaled (292531140378839939/250000000000000000:ℚ) (12592624470350,12596965593652)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (193/256:ℚ) (5463351154626,5478806244421)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (594973757519/411159552000:ℚ) (21970412884283,22051751655020)⟩,⟨powerIntervalFromScaled (442748074432688251/1000000000000000000:ℚ) (3020181598524,3025584842356), powerIntervalFromScaled (234099839643653021/500000000000000000:ℚ) (3278717014070,3284180049480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631), powerIntervalFromScaled (105078058507/68526592000:ℚ) (24856540840625,24963025421441)⟩,⟨powerIntervalFromScaled (729226206316888251/1000000000000000000:ℚ) (6287505176732,6291862382505), powerIntervalFromScaled (379663527964703021/500000000000000000:ℚ) (6672555521022,6676587070480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075), powerIntervalFromScaled (338774631329/205579776000:ℚ) (28977569071831,29122674395157)⟩,⟨powerIntervalFromScaled (1140404053055688251/1000000000000000000:ℚ) (12126116055885,12129611713533), powerIntervalFromScaled (587645976650503021/500000000000000000:ℚ) (12674305075299,12678796921291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5463351154626,5478806244421), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (21970412884283,22051751655020), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606)⟩,⟨powerIntervalFromScaled (444673178059724299/1000000000000000000:ℚ) (3039498520709,3044907340777), powerIntervalFromScaled (235122398702290303/500000000000000000:ℚ) (3299783916846,3305250449330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (24856540840625,24963025421441), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24965778697839,25073247436196)⟩,⟨powerIntervalFromScaled (733285973693924299/1000000000000000000:ℚ) (6339010083640,6343325721251), powerIntervalFromScaled (381769048631790303/500000000000000000:ℚ) (6727003531208,6730986310985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (28977569071831,29122674395157), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258)⟩,⟨powerIntervalFromScaled (1145388796814524299/1000000000000000000:ℚ) (12203967136161,12207602044064), powerIntervalFromScaled (590222575284890303/500000000000000000:ℚ) (12755928605246,12760571856300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (195/256:ℚ) (5585223318527,5600445767955)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22146244725132,22229066339824)⟩,⟨powerIntervalFromScaled (89315383402876521/200000000000000000:ℚ) (3058639715405,3064053880139), powerIntervalFromScaled (472268476630668557/1000000000000000000:ℚ) (3320672360367,3326142162011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24965778697839,25073247436196), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25075270716597,25183728174456)⟩,⟨powerIntervalFromScaled (147466240195476521/200000000000000000:ℚ) (6390463855266,6394737342647), powerIntervalFromScaled (767734660093868557/1000000000000000000:ℚ) (6781404774629,6785338170110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29214805641689,29362222883463)⟩,⟨powerIntervalFromScaled (230071847898476521/200000000000000000:ℚ) (12281752666289,12285527450135), powerIntervalFromScaled (1185584130994568557/1000000000000000000:ℚ) (12837492937588,12842288265430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5585223318527,5600445767955), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22146244725132,22229066339824), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (22422963455584253/50000000000000000:ℚ) (3077603579332,3083022862807), powerIntervalFromScaled (474270692710828737/1000000000000000000:ℚ) (3341380659141,3346853508080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25075270716597,25183728174456), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647)⟩,⟨powerIntervalFromScaled (37068093412909253/50000000000000000:ℚ) (6441864416468,6446095180163), powerIntervalFromScaled (771916722657728737/1000000000000000000:ℚ) (6835757112046,6839640517552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29214805641689,29362222883463), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742)⟩,⟨powerIntervalFromScaled (57765768038369253/50000000000000000:ℚ) (12359470605635,12363385880847), powerIntervalFromScaled (1190708872367228737/1000000000000000000:ℚ) (12918995961516,12923944027254)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (197/256:ℚ) (5708528823274,5723503274349)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22322820318628,22407137701091)⟩,⟨powerIntervalFromScaled (450320212278537619/1000000000000000000:ℚ) (3096388529419,3101812711299), powerIntervalFromScaled (238125710755726631/500000000000000000:ℚ) (3361907147758,3367382828118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25295017510188,25405466119067)⟩,⟨powerIntervalFromScaled (745377955733837619/1000000000000000000:ℚ) (6493209707553,6497397182690), powerIntervalFromScaled (388042131654526631/500000000000000000:ℚ) (6890058419592,6893891238358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29453068656731,29602817011953)⟩,⟨powerIntervalFromScaled (1160257140426137619/1000000000000000000:ℚ) (12437118925240,12441175297004), powerIntervalFromScaled (597909676298826631/500000000000000000:ℚ) (13000435577913,13005537032066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5708528823274,5723503274349), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22322820318628,22407137701091), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907)⟩,⟨powerIntervalFromScaled (28259982784485269/62500000000000000:ℚ) (3114993002623,3120421868103), powerIntervalFromScaled (239105319509457147/500000000000000000:ℚ) (3382250180722,3387728482564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25295017510188,25405466119067), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25405272420442,25516723473881)⟩,⟨powerIntervalFromScaled (46836215231735269/62500000000000000:ℚ) (6544497684089,6548641314355), powerIntervalFromScaled (390118630258157147/500000000000000000:ℚ) (6944306588585,6948088232732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29453068656731,29602817011953), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834)⟩,⟨powerIntervalFromScaled (72824034897629019/62500000000000000:ℚ) (12514695607706,12518893670999), powerIntervalFromScaled (600457774855807147/500000000000000000:ℚ) (13081809699231,13087065181755)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (199/256:ℚ) (5833269718010,5847980645892)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22500140025350,22585966133893)⟩,⟨powerIntervalFromScaled (113494446019476263/250000000000000000:ℚ) (3133415455773,3138848795522), powerIntervalFromScaled (240074160669261791/500000000000000000:ℚ) (3402408132297,3407888851558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25405272420442,25516723473881), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25515781763082,25628239849123)⟩,⟨powerIntervalFromScaled (188341578146901263/250000000000000000:ℚ) (6595726316718,6599825554330), powerIntervalFromScaled (392187846430761791/500000000000000000:ℚ) (6998499525345,7002229415856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29692358625933,29844457339015)⟩,⟨powerIntervalFromScaled (292524398643776263/250000000000000000:ℚ) (12592198647104,12596538986723), powerIntervalFromScaled (602998720925361791/500000000000000000:ℚ) (13163116249411,13168526389728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5833269718010,5847980645892), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22500140025350,22585966133893), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (56971796138946907/125000000000000000:ℚ) (3151654365406,3157091975510), powerIntervalFromScaled (48206444469333031/100000000000000000:ℚ) (3422379396343,3427862334783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25515781763082,25628239849123), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700)⟩,⟨powerIntervalFromScaled (94667317860596907/125000000000000000:ℚ) (6646893590982,6650947896663), powerIntervalFromScaled (78849953903973031/100000000000000000:ℚ) (7052635151031,7056312717721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29692358625933,29844457339015), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007)⟩,⟨powerIntervalFromScaled (146874528646234407/125000000000000000:ℚ) (12669626048859,12674109239449), powerIntervalFromScaled (121106500727043031/100000000000000000:ℚ) (13244353163763,13249918580788)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (201/256:ℚ) (5959448034062,5973879748323)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22678204204714,22765552032043)⟩,⟨powerIntervalFromScaled (457549458014663613/1000000000000000000:ℚ) (3169708227614,3175149909517), powerIntervalFromScaled (4839589854226551/10000000000000000:ℚ) (3442162386169,3447647351305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25737564015043,25852049956388)⟩,⟨powerIntervalFromScaled (761296115213263613/1000000000000000000:ℚ) (6697997507148,6702006350096), powerIntervalFromScaled (7926087778571551/10000000000000000:ℚ) (7106711401457,7110336082950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007), powerIntervalFromScaled (4586291291/2741063680:ℚ) (29932676056586,30087144421212)⟩,⟨powerIntervalFromScaled (1179880442355163613/1000000000000000000:ℚ) (12746975829658,12751602435744), powerIntervalFromScaled (12161182243395551/10000000000000000:ℚ) (13325518388883,13331239691053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5959448034062,5973879748323), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22678204204714,22765552032043), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345)⟩,⟨powerIntervalFromScaled (229651514627752217/500000000000000000:ℚ) (3187575557893,3193021118342), powerIntervalFromScaled (242915959990681161/500000000000000000:ℚ) (3461755534382,3467242339438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25737564015043,25852049956388), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834)⟩,⟨powerIntervalFromScaled (382619505144202217/500000000000000000:ℚ) (6749036080032,6752998937895), powerIntervalFromScaled (398351694115131161/500000000000000000:ℚ) (7160726226927,7164297470628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (29932676056586,30087144421212), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917)⟩,⟨powerIntervalFromScaled (592375107221352217/500000000000000000:ℚ) (12824246017347,12829016593361), powerIntervalFromScaled (610578535769281161/500000000000000000:ℚ) (13406609882542,13412487667842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (203/256:ℚ) (6087065785274,6101202431135)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345), powerIntervalFromScaled (606127698149/411159552000:ℚ) (22857013214980,22945895788096)⟩,⟨powerIntervalFromScaled (92207012281427437/200000000000000000:ℚ) (3205254890995,3210704141975), powerIntervalFromScaled (243841612469428971/500000000000000000:ℚ) (3481157292749,3486645756591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834), powerIntervalFromScaled (321730694891/205579776000:ℚ) (25960364803924,26076897030558)⟩,⟨powerIntervalFromScaled (153833441785207437/200000000000000000:ℚ) (6800007338833,6803923697683), powerIntervalFromScaled (400391674592528971/500000000000000000:ℚ) (7214677592077,7218194854148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30174021454314,30330878813297)⟩,⟨powerIntervalFromScaled (237921105169267437/200000000000000000:ℚ) (12901434650843,12906349741152), powerIntervalFromScaled (613090763729478971/500000000000000000:ℚ) (13487625613599,13493660469593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6087065785274,6101202431135), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (22857013214980,22945895788096), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171)⟩,⟨powerIntervalFromScaled (462745533147129873/1000000000000000000:ℚ) (3222744780787,3228197539468), powerIntervalFromScaled (244756438488768147/500000000000000000:ℚ) (3500366132049,3505856079130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (25960364803924,26076897030558), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951)⟩,⟨powerIntervalFromScaled (773080692041529873/1000000000000000000:ℚ) (6850909326974,6854778681275), powerIntervalFromScaled (402424319927768147/500000000000000000:ℚ) (7268563475708,7272026221036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30174021454314,30330878813297), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415)⟩,⟨powerIntervalFromScaled (1194446357080529873/1000000000000000000:ℚ) (12978539780022,12983599918960), powerIntervalFromScaled (615595785400968147/500000000000000000:ℚ) (13568563561903,13574756065761)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (205/256:ℚ) (6216124968332,6229950527880)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23036567413256,23126997793366)⟩,⟨powerIntervalFromScaled (11610860581392507/25000000000000000:ℚ) (3240043800109,3245499888785), powerIntervalFromScaled (491320852891539621/1000000000000000000:ℚ) (3519380541939,3524871802241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26184184665685,26302781659276)⟩,⟨powerIntervalFromScaled (19424486016215007/25000000000000000:ℚ) (6901740101933,6905561954519), powerIntervalFromScaled (808899239482539621/1000000000000000000:ℚ) (7322381870626,7325789572800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30416395323080,30575661068221)⟩,⟨powerIntervalFromScaled (29981817218997507/25000000000000000:ℚ) (13055559465640,13060765177537), powerIntervalFromScaled (1236187180377039621/1000000000000000000:ℚ) (13649421718196,13655772436722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6216124968332,6229950527880), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23036567413256,23126997793366), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404)⟩,⟨powerIntervalFromScaled (58262713826959707/125000000000000000:ℚ) (3257150540647,3262609786675), powerIntervalFromScaled (123276782396642173/250000000000000000:ℚ) (3538199030831,3543691439799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26184184665685,26302781659276), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672)⟩,⟨powerIntervalFromScaled (97607929482322207/125000000000000000:ℚ) (6952497735093,6956271597134), powerIntervalFromScaled (203233781853342173/250000000000000000:ℚ) (7376130783498,7379482924783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30416395323080,30575661068221), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557)⟩,⟨powerIntervalFromScaled (150510562699759707/125000000000000000:ℚ) (13132491779238,13137843578447), powerIntervalFromScaled (310292083775467173/250000000000000000:ℚ) (13730198084035,13736707573695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (207/256:ℚ) (6346627563072,6360125856462)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23216867155508,23308858437928)⟩,⟨powerIntervalFromScaled (233873687105368361/500000000000000000:ℚ) (3274063612793,3279525848538), powerIntervalFromScaled (494871684078167881/1000000000000000000:ℚ) (3556820125752,3562313524243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26409024134405,26529704428148)⟩,⟨powerIntervalFromScaled (392366329439718361/500000000000000000:ℚ) (7003180311590,7006905702568), powerIntervalFromScaled (816956283100167881/1000000000000000000:ℚ) (7429808234698,7433104306001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30659798165198,30821491737151)⟩,⟨powerIntervalFromScaled (604440888203268361/500000000000000000:ℚ) (13209334803044,13214833193972), powerIntervalFromScaled (1246135014000467881/1000000000000000000:ℚ) (13810890671692,13817559478642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6346627563072,6360125856462), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23216867155508,23308858437928), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (7333928017581579/15625000000000000:ℚ) (3290781645531,3296246708300), powerIntervalFromScaled (1939900365197397/3906250000000000:ℚ) (3575242372225,3580736606442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26409024134405,26529704428148), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590)⟩,⟨powerIntervalFromScaled (24643346594216283/31250000000000000:ℚ) (7053785930157,7057462377837), powerIntervalFromScaled (6413770985147919/7812500000000000:ℚ) (7483412258151,7486651759001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30659798165198,30821491737151), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621)⟩,⟨powerIntervalFromScaled (4740876930055551/3906250000000000:ℚ) (13286086629899,13291732107034), powerIntervalFromScaled (39096474881313551/31250000000000000:ℚ) (13891497504062,13898326164179)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712)⟩,⟨powerIntervalFromScaled (463492805742141371/1000000000000000000:ℚ) (3230395319568,3235849568005), powerIntervalFromScaled (507494994364388921/1000000000000000000:ℚ) (3690938560886,3696434832707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284)⟩,⟨powerIntervalFromScaled (784945772862941371/1000000000000000000:ℚ) (7005975286708,7009697988716), powerIntervalFromScaled (836391361021588921/1000000000000000000:ℚ) (7690987254362,7694002327512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115)⟩,⟨powerIntervalFromScaled (1210951694865641371/1000000000000000000:ℚ) (13242534940818,13248096874298), powerIntervalFromScaled (1268408195804688921/1000000000000000000:ℚ) (14174603754236,14181999374313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045)⟩,⟨powerIntervalFromScaled (116637920517613689/250000000000000000:ℚ) (3261772277598,3267232353602), powerIntervalFromScaled (63863708588063683/125000000000000000:ℚ) (3727489932087,3732985713984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331)⟩,⟨powerIntervalFromScaled (198124941130388689/250000000000000000:ℚ) (7105275118054,7108901212149), powerIntervalFromScaled (105547776004138683/125000000000000000:ℚ) (7799205720649,7802100461380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794)⟩,⟨powerIntervalFromScaled (305090855729438689/250000000000000000:ℚ) (13393827093433,13399680162748), powerIntervalFromScaled (159786548297426183/125000000000000000:ℚ) (14336970761037,14344695377316)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316)⟩,⟨powerIntervalFromScaled (58690443714956747/125000000000000000:ℚ) (3292349374588,3297814695947), powerIntervalFromScaled (128559255093626091/250000000000000000:ℚ) (3763217089868,3768711875718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326)⟩,⟨powerIntervalFromScaled (99999274751056747/125000000000000000:ℚ) (7204232161641,7207759922113), powerIntervalFromScaled (213078437568876091/250000000000000000:ℚ) (7907097576208,7909870118446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665)⟩,⟨powerIntervalFromScaled (153714565199569247/125000000000000000:ℚ) (13544717920363,13550863903236), powerIntervalFromScaled (322029571927351091/250000000000000000:ℚ) (14498962806877,14507018405076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (29525515402941433/62500000000000000:ℚ) (3322116620313,3327586640727), powerIntervalFromScaled (129369217739153937/250000000000000000:ℚ) (3798109161842,3803602486135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891)⟩,⟨powerIntervalFromScaled (50464308039935183/62500000000000000:ℚ) (7302831885283,7306259650802), powerIntervalFromScaled (215046457132928937/250000000000000000:ℚ) (8014647668571,8017296214359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008)⟩,⟨powerIntervalFromScaled (77438177695022683/62500000000000000:ℚ) (13695192711305,13701633308000), powerIntervalFromScaled (324471434310853937/250000000000000000:ℚ) (14660564517239,14668953001749)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940)⟩,⟨powerIntervalFromScaled (237602805749291349/500000000000000000:ℚ) (3351064310314,3356538518404), powerIntervalFromScaled (520629043666767079/1000000000000000000:ℚ) (3832155556673,3837646993520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693)⟩,⟨powerIntervalFromScaled (407401906572841349/500000000000000000:ℚ) (7401059958625,7404386131778), powerIntervalFromScaled (867998285142067079/1000000000000000000:ℚ) (8121841045433,8124363864478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379)⟩,⟨powerIntervalFromScaled (624123120573491349/500000000000000000:ℚ) (13845236915822,13851973749619), powerIntervalFromScaled (1307594574010667079/1000000000000000000:ℚ) (14821760677714,14830483872056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953)⟩,⟨powerIntervalFromScaled (238957742790818809/500000000000000000:ℚ) (3379183022779,3384660941098), powerIntervalFromScaled (523693363324151681/1000000000000000000:ℚ) (3865345961003,3870835123148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458)⟩,⟨powerIntervalFromScaled (411059354826168809/500000000000000000:ℚ) (7498902249135,7502125295956), powerIntervalFromScaled (875750963974651681/1000000000000000000:ℚ) (8228662950762,8231058379979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629)⟩,⟨powerIntervalFromScaled (628711285373518809/500000000000000000:ℚ) (13994836140882,14001870758556), powerIntervalFromScaled (1317244638591751681/1000000000000000000:ℚ) (14982536231578,14991595878868)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24592915069339,24697033950244)⟩,⟨powerIntervalFromScaled (480537710838849013/1000000000000000000:ℚ) (3406463615630,3411944799660), powerIntervalFromScaled (263334828161825553/500000000000000000:ℚ) (3897670336583,3903156874403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985)⟩,⟨powerIntervalFromScaled (829373477648049013/1000000000000000000:ℚ) (7596344818264,7599463267765), powerIntervalFromScaled (441721855198875553/500000000000000000:ℚ) (8335098821082,8337365264128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911)⟩,⟨powerIntervalFromScaled (1266539688378349013/1000000000000000000:ℚ) (14143976148482,14151310020782), powerIntervalFromScaled (663417886545175553/500000000000000000:ℚ) (15142876277450,15152274040864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24592915069339,24697033950244), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (96614426164509451/200000000000000000:ℚ) (3432897223783,3438381260931), powerIntervalFromScaled (132389437651735183/250000000000000000:ℚ) (3929118917550,3934602518049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158)⟩,⟨powerIntervalFromScaled (167313595592469451/200000000000000000:ℚ) (7693373917753,7696386361449), powerIntervalFromScaled (222769092812985183/250000000000000000:ℚ) (8441134281882,8443270208698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694)⟩,⟨powerIntervalFromScaled (255119490372069451/200000000000000000:ℚ) (14292642853337,14300277375464), powerIntervalFromScaled (334091955276385183/250000000000000000:ℚ) (15302766067013,15312503530254)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (315890880799/205579776000:ℚ) (24966966099599,25074445548082)⟩,⟨powerIntervalFromScaled (97103718094127409/200000000000000000:ℚ) (3458475256596,3463961765178), powerIntervalFromScaled (532357475635723051/1000000000000000000:ℚ) (3959682207886,3965162593682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963)⟩,⟨powerIntervalFromScaled (168740414548287409/200000000000000000:ℚ) (7789975986097,7792881077526), powerIntervalFromScaled (898648794823823051/1000000000000000000:ℚ) (8546755144184,8548759090521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694), powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771)⟩,⟨powerIntervalFromScaled (256919144070127409/200000000000000000:ℚ) (14440822320663,14448758812752), powerIntervalFromScaled (1345840627704623051/1000000000000000000:ℚ) (15462191002818,15472269670580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (24966966099599,25074445548082), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948)⟩,⟨powerIntervalFromScaled (121969234020431097/250000000000000000:ℚ) (3483189395466,3488678023690), powerIntervalFromScaled (535068662364963109/1000000000000000000:ℚ) (3989350979018,3994827907324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499)⟩,⟨powerIntervalFromScaled (212693906356056097/250000000000000000:ℚ) (7886137645129,7888934099377), powerIntervalFromScaled (906160830820063109/1000000000000000000:ℚ) (8651947401228,8653817968183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275)⟩,⟨powerIntervalFromScaled (323383588580031097/250000000000000000:ℚ) (14588500763999,14596740471599), powerIntervalFromScaled (1355254039397663109/1000000000000000000:ℚ) (15621136636152,15631557934594)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773)⟩,⟨powerIntervalFromScaled (9468776095320879/20000000000000000:ℚ) (3332771706481,3338243311926), powerIntervalFromScaled (556828748919711177/1000000000000000000:ℚ) (4230017289651,4235454207786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811)⟩,⟨powerIntervalFromScaled (16821605803876879/20000000000000000:ℚ) (7754429938571,7757374740649), powerIntervalFromScaled (937607142723511177/1000000000000000000:ℚ) (9096727448941,9098013244190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849)⟩,⟨powerIntervalFromScaled (25714100100098879/20000000000000000:ℚ) (14459123199004,14467097144362), powerIntervalFromScaled (1390506068027311177/1000000000000000000:ℚ) (16220943340337,16232679236688)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088)⟩,⟨powerIntervalFromScaled (7459160374724609/15625000000000000:ℚ) (3373685715939,3379162936461), powerIntervalFromScaled (561959724853733171/1000000000000000000:ℚ) (4287418635264,4292842946857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679)⟩,⟨powerIntervalFromScaled (26706130518052343/31250000000000000:ℚ) (7938232792838,7940969661768), powerIntervalFromScaled (952537170112833171/1000000000000000000:ℚ) (9310378689786,9311371959085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646)⟩,⟨powerIntervalFromScaled (40717361419314843/31250000000000000:ℚ) (14744669022551,14753231813287), powerIntervalFromScaled (1409245745009533171/1000000000000000000:ℚ) (16542711678708,16555166572964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (7515283384440713/15625000000000000:ℚ) (3411052500303,3416534201538), powerIntervalFromScaled (566734050716203821/1000000000000000000:ℚ) (4341051557661,4346463053419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363)⟩,⟨powerIntervalFromScaled (13560422431690713/15625000000000000:ℚ) (8120036438423,8122561391624), powerIntervalFromScaled (967223520969103821/1000000000000000000:ℚ) (9522082560493,9522778759214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999)⟩,⟨powerIntervalFromScaled (41248896317334551/31250000000000000:ℚ) (15027953398078,15037108558752), powerIntervalFromScaled (1427745653532703821/1000000000000000000:ℚ) (16862330513546,16875508888589)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220)⟩,⟨powerIntervalFromScaled (2421066300897527/5000000000000000:ℚ) (3444820321035,3450305545509), powerIntervalFromScaled (571150435341735229/1000000000000000000:ℚ) (4390852766812,4396251476509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208)⟩,⟨powerIntervalFromScaled (4404459195488527/5000000000000000:ℚ) (8299743023244,8302052538909), powerIntervalFromScaled (981665050440535229/1000000000000000000:ℚ) (9731734332495,9732129423867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684)⟩,⟨powerIntervalFromScaled (6683656520568527/5000000000000000:ℚ) (15308873680074,15318624169275), powerIntervalFromScaled (1446004624288135229/1000000000000000000:ℚ) (17179690182934,17193595908629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952)⟩,⟨powerIntervalFromScaled (487090491269613659/1000000000000000000:ℚ) (3474941647644,3480429597688), powerIntervalFromScaled (14380190219718239/25000000000000000:ℚ) (4436762983690,4442149159243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048)⟩,⟨powerIntervalFromScaled (893669576721513659/1000000000000000000:ℚ) (8477257295648,8479348304789), powerIntervalFromScaled (24896515844958239/25000000000000000:ℚ) (9939231841987,9939322289304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254)⟩,⟨powerIntervalFromScaled (1353254398488513659/1000000000000000000:ℚ) (15587329372059,15597677590232), powerIntervalFromScaled (36600537710473239/25000000000000000:ℚ) (17494683177019,17509319517839)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27471467936912,27602113972451)⟩,⟨powerIntervalFromScaled (489608704841990817/1000000000000000000:ℚ) (3501373123660,3506863144149), powerIntervalFromScaled (578904321654004643/1000000000000000000:ℚ) (4478726899990,4484100998359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600)⟩,⟨powerIntervalFromScaled (906199255627790817/1000000000000000000:ℚ) (8652486526071,8654356404507), powerIntervalFromScaled (1009809165768904643/1000000000000000000:ℚ) (10144258173504,10144475414742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365)⟩,⟨powerIntervalFromScaled (1369532950169890817/1000000000000000000:ℚ) (15863222073841,15874169871145), powerIntervalFromScaled (1481795176845404643/1000000000000000000:ℚ) (17807204085998,17822573708676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27471467936912,27602113972451), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (245883396845487231/500000000000000000:ℚ) (3524075540677,3529567101592), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (459239949886687231/500000000000000000:ℚ) (8825340434188,8826986994476), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (692782980587787231/500000000000000000:ℚ) (16136455431772,16148004115947), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T6Pack4Fast.wy smallRowParametersB3T6Pack4Fast.wz smallRowParametersB3T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6258473273129/8000000000000:ℚ),(5474537273129/8000000000000:ℚ),(-67447/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (409375663/1284873600:ℚ) (864927799150,874877484001)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (864927799150,874877484001), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1210145509707,1222146868491)⟩,⟨powerIntervalFromScaled (29913826644937313/40000000000000000:ℚ) (6524823674477,6528984194726), powerIntervalFromScaled (848939949707889741/1000000000000000000:ℚ) (7861146284289,7863971141185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (27325302855853313/40000000000000000:ℚ) (5712257890714,5717035345249), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574)⟩,⟨powerIntervalFromScaled (28970105080605313/40000000000000000:ℚ) (6224590328260,6228997456344), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1210145509707,1222146868491), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1406026528335,1418975358086)⟩,⟨powerIntervalFromScaled (395969628303890123/500000000000000000:ℚ) (7097891722751,7101525071673), powerIntervalFromScaled (842613619751235819/1000000000000000000:ℚ) (7775212468612,7778134082695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263)⟩,⟨powerIntervalFromScaled (362046628045040123/500000000000000000:ℚ) (6222577660512,6226986370020), powerIntervalFromScaled (778166366546435819/1000000000000000000:ℚ) (6917238723703,6921045981445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574), powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447)⟩,⟨powerIntervalFromScaled (382501236435840123/500000000000000000:ℚ) (6745970746633,6749936382615), powerIntervalFromScaled (819132570386235819/1000000000000000000:ℚ) (7458910789137,7462176218660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1406026528335,1418975358086), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1617630529539,1631458985891)⟩,⟨powerIntervalFromScaled (399498874547262803/500000000000000000:ℚ) (7191049788336,7194590765788), powerIntervalFromScaled (848852784717527763/1000000000000000000:ℚ) (7859960228112,7862786430018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (364092983662512803/500000000000000000:ℚ) (6274329635557,6278697374049), powerIntervalFromScaled (781244267160327763/1000000000000000000:ℚ) (6957480987131,6961250107725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799)⟩,⟨powerIntervalFromScaled (384242229401862803/500000000000000000:ℚ) (6791139360483,6795063850300), powerIntervalFromScaled (822025241062427763/1000000000000000000:ℚ) (7497649448414,7500873827780)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1617630529539,1631458985891), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1845102471647,1859731732232)⟩,⟨powerIntervalFromScaled (401059874123078549/500000000000000000:ℚ) (7232377574796,7235876995647), powerIntervalFromScaled (1702355781848899/2000000000000000:ℚ) (7891617575392,7894407785907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (364256674206028549/500000000000000000:ℚ) (6278475252535,6282839681407), powerIntervalFromScaled (1561146754452099/2000000000000000:ℚ) (6948703026553,6952480495597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845)⟩,⟨powerIntervalFromScaled (383897729442428549/500000000000000000:ℚ) (6782193954993,6786126629269), powerIntervalFromScaled (1641537215537299/2000000000000000:ℚ) (7480812733550,7484054991027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1845102471647,1859731732232), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2088579602903,2103920370590)⟩,⟨powerIntervalFromScaled (200329251025567389/250000000000000000:ℚ) (7221743940856,7225254087950), powerIntervalFromScaled (849602826591339759/1000000000000000000:ℚ) (7870167936895,7872982554341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (181272716574542389/250000000000000000:ℚ) (6235179729152,6239578520786), powerIntervalFromScaled (776171936617239759/1000000000000000000:ℚ) (6891202239554,6895033985863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157)⟩,⟨powerIntervalFromScaled (190736393161392389/250000000000000000:ℚ) (6719333750518,6723323440102), powerIntervalFromScaled (815374673058739759/1000000000000000000:ℚ) (7408680863863,7411999073486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2088579602903,2103920370590), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2348192297483,2364145253020)⟩,⟨powerIntervalFromScaled (796603752960010653/1000000000000000000:ℚ) (7159410319031,7162982871823), powerIntervalFromScaled (422072285054774833/500000000000000000:ℚ) (7795980472821,7798878832363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (717936196125510653/1000000000000000000:ℚ) (6144980667104,6149449603808), powerIntervalFromScaled (384030465950074833/500000000000000000:ℚ) (6785640191102,6789569714382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183)⟩,⟨powerIntervalFromScaled (753947458543710653/1000000000000000000:ℚ) (6603204308929,6607297016666), powerIntervalFromScaled (402929308010374833/500000000000000000:ℚ) (7281970676527,7285419764958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2348192297483,2364145253020), powerIntervalFromScaled (404486717/755808000:ℚ) (2624064759695,2640520971338)⟩,⟨powerIntervalFromScaled (196999244926789921/250000000000000000:ℚ) (7046030694887,7049714678285), powerIntervalFromScaled (834823560610434721/1000000000000000000:ℚ) (7669811599105,7672849953659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755)⟩,⟨powerIntervalFromScaled (185204147466364921/250000000000000000:ℚ) (6434903132358,6439139718137), powerIntervalFromScaled (792239154884634721/1000000000000000000:ℚ) (7101841883823,7105471352793)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2624064759695,2640520971338), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3225058463818,3242157774150)⟩,⟨powerIntervalFromScaled (186154176023398941/250000000000000000:ℚ) (6483467178472,6487662914114), powerIntervalFromScaled (33356835827732621/40000000000000000:ℚ) (7657628128225,7660679838302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (164931432394798941/250000000000000000:ℚ) (5426971201114,5431925516912), powerIntervalFromScaled (30122689223664621/40000000000000000:ℚ) (6591878884675,6595981476987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311)⟩,⟨powerIntervalFromScaled (171916169444373941/250000000000000000:ℚ) (5768033288207,5772773646754), powerIntervalFromScaled (31471829513500621/40000000000000000:ℚ) (7030252413646,7033951689394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3225058463818,3242157774150), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3892451708991,3909651780570)⟩,⟨powerIntervalFromScaled (176208192940613359/250000000000000000:ℚ) (5980878826698,5985470294150), powerIntervalFromScaled (198003603738202397/250000000000000000:ℚ) (7098881617717,7102513994646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602)⟩,⟨powerIntervalFromScaled (159283866439813359/250000000000000000:ℚ) (5156105777037,5161207314521), powerIntervalFromScaled (183768643920027397/250000000000000000:ℚ) (6361744038561,6366041129350)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3892451708991,3909651780570), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5429671167650,5445188324385)⟩,⟨powerIntervalFromScaled (284862352345668081/500000000000000000:ℚ) (4374755730973,4380158666129), powerIntervalFromScaled (369222414550562769/500000000000000000:ℚ) (6404652097760,6408913853413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (335351426706762769/500000000000000000:ℚ) (5560180774382,5565055223193)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5429671167650,5445188324385), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9333663905055,9336671986394)⟩,⟨powerIntervalFromScaled (970114006803/5000000000000:ℚ) (898486070704,901724130434), powerIntervalFromScaled (160895100431601059/250000000000000000:ℚ) (5232930599854,5237992491082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9333663905055,9336671986394), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14351692043082,14376055510886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18078130260878687/40000000000000000:ℚ) (3112903051211,3118331398846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484102085081234721/1000000000000000000:ℚ) (3443658126729,3449143238183)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14351692043082,14376055510886), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17290113333981,17334617448171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (349921675752412221/1000000000000000000:ℚ) (2137335262256,2142264592297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (412096637676212221/1000000000000000000:ℚ) (2717987538835,2723278735892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038)⟩,⟨powerIntervalFromScaled (30939650803576073/250000000000000000:ℚ) (464038975961,466170955722), powerIntervalFromScaled (627800345539112221/1000000000000000000:ℚ) (5045475370336,5050630992212)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17290113333981,17334617448171), powerIntervalFromScaled (69242860141/51394944000:ℚ) (18868540172414,18924867469911)⟩,⟨powerIntervalFromScaled (93652402504905591/1000000000000000000:ℚ) (308080320391,309685084600), powerIntervalFromScaled (22021573247851649/62500000000000000:ℚ) (2159123069180,2164069880137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (155372836224505591/1000000000000000000:ℚ) (648244718731,650898075908), powerIntervalFromScaled (25408483020020399/62500000000000000:ℚ) (2664262374361,2669528548990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174)⟩,⟨powerIntervalFromScaled (369424310275805591/1000000000000000000:ℚ) (2314652429993,2319714674418), powerIntervalFromScaled (40917818474495399/62500000000000000:ℚ) (5366148835270,5371138002436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (18868540172414,18924867469911), powerIntervalFromScaled (720253777/513949440:ℚ) (20520302731854,20589671373859)⟩,⟨powerIntervalFromScaled (29624640447990311/200000000000000000:ℚ) (604288406911,606825454393), powerIntervalFromScaled (425506849455208923/1000000000000000000:ℚ) (2848946415812,2854292022487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (40379286147030311/200000000000000000:ℚ) (952572317444,955921872528), powerIntervalFromScaled (470772081938608923/1000000000000000000:ℚ) (3305222497137,3310689899751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554)⟩,⟨powerIntervalFromScaled (89609643153650311/200000000000000000:ℚ) (3073459203582,3078877383342), powerIntervalFromScaled (753408680524708923/1000000000000000000:ℚ) (6596271401699,6600370163764)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20520302731854,20589671373859), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21373803110274,21450160460999)⟩,⟨powerIntervalFromScaled (32223829970246907/125000000000000000:ℚ) (1364164496816,1368227557264), powerIntervalFromScaled (204020279942603021/500000000000000000:ℚ) (2678767044448,2684040132725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (37836284054159407/125000000000000000:ℚ) (1727172726082,1731706878931), powerIntervalFromScaled (224243888358553021/500000000000000000:ℚ) (3077891068594,3083310428322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759)⟩,⟨powerIntervalFromScaled (72868200217309407/125000000000000000:ℚ) (4524746379294,4530106558845), powerIntervalFromScaled (374568961830603021/500000000000000000:ℚ) (6541398412747,6545544709574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21373803110274,21450160460999), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22245777672051,22329441611731)⟩,⟨powerIntervalFromScaled (2227070223451727/7812500000000000:ℚ) (1581426417703,1585786659198), powerIntervalFromScaled (4403479433914551/10000000000000000:ℚ) (2996153327223,3001549377157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (10161816688447533/31250000000000000:ℚ) (1918979423605,1923714638936), powerIntervalFromScaled (4757389476650551/10000000000000000:ℚ) (3356592479824,3362067445079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083)⟩,⟨powerIntervalFromScaled (2434532837111801/3906250000000000:ℚ) (4991714998430,4996895600319), powerIntervalFromScaled (7949181805266551/10000000000000000:ℚ) (7137160257814,7140754890730)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22245777672051,22329441611731), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23136271560294,23227564282844)⟩,⟨powerIntervalFromScaled (19475422572135183/62500000000000000:ℚ) (1802451633712,1807068308988), powerIntervalFromScaled (471944152277588921/1000000000000000000:ℚ) (3317321847122,3322791137636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (21668694426328933/62500000000000000:ℚ) (2108473237695,2113378899444), powerIntervalFromScaled (502039802050888921/1000000000000000000:ℚ) (3632784437183,3638280372419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887)⟩,⟨powerIntervalFromScaled (41442113895953933/62500000000000000:ℚ) (5467491525960,5472422058293), powerIntervalFromScaled (840265305481888921/1000000000000000000:ℚ) (7743390987598,7746348072562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23136271560294,23227564282844), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24045329193432,24144577146252)⟩,⟨powerIntervalFromScaled (67481555983609451/200000000000000000:ℚ) (2025963708283,2030798423826), powerIntervalFromScaled (502819760697967079/1000000000000000000:ℚ) (3641080959784,3646577027521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (73448832480689451/200000000000000000:ℚ) (2294607325921,2299655592349), powerIntervalFromScaled (527379988589967079/1000000000000000000:ℚ) (3905397685579,3910883536644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563)⟩,⟨powerIntervalFromScaled (140487661922689451/200000000000000000:ℚ) (5951045276099,5955658303256), powerIntervalFromScaled (885170564029067079/1000000000000000000:ℚ) (8359051345531,8361288481006)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24045329193432,24144577146252), powerIntervalFromScaled (31592668639/20557977600:ℚ) (24972994289775,25080528115453)⟩,⟨powerIntervalFromScaled (7249203953286879/20000000000000000:ℚ) (2250817518991,2255834336411), powerIntervalFromScaled (532965732372823051/1000000000000000000:ℚ) (3966332260477,3971811900066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (7736091934858879/20000000000000000:ℚ) (2476428101238,2481593851107), powerIntervalFromScaled (551749564356523051/1000000000000000000:ℚ) (4173439393732,4178887599840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456)⟩,⟨powerIntervalFromScaled (14826532966922879/20000000000000000:ℚ) (6441414709628,6445645849776), powerIntervalFromScaled (929625600873123051/1000000000000000000:ℚ) (8983162115212,8984600367027)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (24972994289775,25080528115453), powerIntervalFromScaled (318709203949/205579776000:ℚ) (25443818112936,25555620161520)⟩,⟨powerIntervalFromScaled (6583116123593359/15625000000000000:ℚ) (2807842561399,2813172078725), powerIntervalFromScaled (514388970596933171/1000000000000000000:ℚ) (3764851240662,3770345968806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (3436992217995117/7812500000000000:ℚ) (2992025480303,2997420265486), powerIntervalFromScaled (530193960991633171/1000000000000000000:ℚ) (3936057484261,3941540385989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29445143410322,29594814079332)⟩,⟨powerIntervalFromScaled (25446714811821093/31250000000000000:ℚ) (7394267800476,7397601061288), powerIntervalFromScaled (918308362378133171/1000000000000000000:ℚ) (8822918477821,8824568202251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (25443818112936,25555620161520), powerIntervalFromScaled (80372930377/51394944000:ℚ) (25919309890804,26035464370636)⟩,⟨powerIntervalFromScaled (3389366060128169/7812500000000000:ℚ) (2931298938104,2936674127856), powerIntervalFromScaled (528337518896403821/1000000000000000000:ℚ) (3915821913074,3921306801549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (14046904492515801/31250000000000000:ℚ) (3088114073658,3093536118905), powerIntervalFromScaled (541103092337703821/1000000000000000000:ℚ) (4055639703879,4061107720668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29445143410322,29594814079332), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266)⟩,⟨powerIntervalFromScaled (13030802897421963/15625000000000000:ℚ) (7658309436198,7661360400188), powerIntervalFromScaled (939586538559403821/1000000000000000000:ℚ) (9124961731093,9126209293911)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (25919309890804,26035464370636), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26399474901440,26520066529658)⟩,⟨powerIntervalFromScaled (2230839787844027/5000000000000000:ℚ) (3054524584594,3059937615422), powerIntervalFromScaled (542097811485535229/1000000000000000000:ℚ) (4066600241877,4072066628654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2294085239989527/5000000000000000:ℚ) (3182620627810,3188065127690), powerIntervalFromScaled (551763284235235229/1000000000000000000:ℚ) (4173591893665,4179040070879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643)⟩,⟨powerIntervalFromScaled (4267630350723527/5000000000000000:ℚ) (7923630303722,7926383926235), powerIntervalFromScaled (960746645984035229/1000000000000000000:ℚ) (9428530939031,9429359287450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26399474901440,26520066529658), powerIntervalFromScaled (163528378313/102789888000:ℚ) (26884318383310,27009432382528)⟩,⟨powerIntervalFromScaled (458305851739013659/1000000000000000000:ℚ) (3177411270998,3182854643431), powerIntervalFromScaled (13891721458658239/25000000000000000:ℚ) (4217075636479,4222515236816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (467882331971113659/1000000000000000000:ℚ) (3275451863054,3280914338396), powerIntervalFromScaled (14054335983328239/25000000000000000:ℚ) (4289814863314,4295238623596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043)⟩,⟨powerIntervalFromScaled (872958117018013659/1000000000000000000:ℚ) (8190129748864,8192571370459), powerIntervalFromScaled (24544694409945739/25000000000000000:ℚ) (9733522222607,9733914717001)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (26884318383310,27009432382528), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27373845535919,27503567630953)⟩,⟨powerIntervalFromScaled (470251668480490817/1000000000000000000:ℚ) (3299854768904,3305321312810), powerIntervalFromScaled (569049687504204643/1000000000000000000:ℚ) (4367141124013,4372546027217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (476695828057690817/1000000000000000000:ℚ) (3366518090353,3371994380966), powerIntervalFromScaled (572332479344704643/1000000000000000000:ℚ) (4404212801947,4409607937744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021)⟩,⟨powerIntervalFromScaled (892266730487590817/1000000000000000000:ℚ) (8457709711575,8459825055995), powerIntervalFromScaled (1002709039011004643/1000000000000000000:ℚ) (10039774598353,10039834186456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27373845535919,27503567630953), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (241002276795837231/500000000000000000:ℚ) (3421754601522,3427237473177), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (242628292550837231/500000000000000000:ℚ) (3455733059221,3461219316397), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (455725564989387231/500000000000000000:ℚ) (8726274590924,8728049762973), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (51813019/171316480:ℚ) (773693729652,783001654273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (773693729652,783001654273), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1380453479153,1393286295821)⟩,⟨powerIntervalFromScaled (75464111083290311/200000000000000000:ℚ) (2387717727602,2392828743441), powerIntervalFromScaled (39866815750582899/62500000000000000:ℚ) (5164831939507,5169929059277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716), powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445)⟩,⟨powerIntervalFromScaled (87567178530810311/200000000000000000:ℚ) (2971070375188,2976458608418), powerIntervalFromScaled (42658481487620399/62500000000000000:ℚ) (5704925316759,5709707587899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634), powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096)⟩,⟨powerIntervalFromScaled (72150775697790311/200000000000000000:ℚ) (2235264153531,2240269495761), powerIntervalFromScaled (39363833227857899/62500000000000000:ℚ) (5069360987932,5074505236438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1380453479153,1393286295821), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (123526207256226073/250000000000000000:ℚ) (3548723775900,3554216762082), powerIntervalFromScaled (733794583020012221/1000000000000000000:ℚ) (6345472096449,6349782474572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (141960891349751073/250000000000000000:ℚ) (4353545885447,4358954253138), powerIntervalFromScaled (793961142615712221/1000000000000000000:ℚ) (7124536922680,7128144036543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (116487106143851073/250000000000000000:ℚ) (3255576590603,3261035551746), powerIntervalFromScaled (717299000027312221/1000000000000000000:ℚ) (6136967909454,6141442982337)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2647045251187,2663537051137)⟩,⟨powerIntervalFromScaled (24148265914353313/40000000000000000:ℚ) (4763512915230,4768789819496), powerIntervalFromScaled (717798608787889741/1000000000000000000:ℚ) (6143250219979,6147720483181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (27325302855853313/40000000000000000:ℚ) (5712257890714,5717035345249), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142)⟩,⟨powerIntervalFromScaled (22742017366333313/40000000000000000:ℚ) (4361511967947,4366918313308), powerIntervalFromScaled (689702749345389741/1000000000000000000:ℚ) (5793171656736,5797895032330)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2647045251187,2663537051137), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2900871180685,2917695682941)⟩,⟨powerIntervalFromScaled (321033612061140123/500000000000000000:ℚ) (5214860650264,5219932018972), powerIntervalFromScaled (698923645603235819/1000000000000000000:ℚ) (5907341117149,5911985324670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263)⟩,⟨powerIntervalFromScaled (362046628045040123/500000000000000000:ℚ) (6222577660512,6226986370020), powerIntervalFromScaled (778166366546435819/1000000000000000000:ℚ) (6917238723703,6921045981445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284)⟩,⟨powerIntervalFromScaled (301552496343990123/500000000000000000:ℚ) (4756538430206,4761818024694), powerIntervalFromScaled (663810648747835819/1000000000000000000:ℚ) (5476421894975,5481347125240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2900871180685,2917695682941), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3167112893464,3184174736033)⟩,⟨powerIntervalFromScaled (321863087040162803/500000000000000000:ℚ) (5234672427403,5239733400137), powerIntervalFromScaled (699368319482527763/1000000000000000000:ℚ) (5912864860843,5917505154053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (364092983662512803/500000000000000000:ℚ) (6274329635557,6278697374049), powerIntervalFromScaled (781244267160327763/1000000000000000000:ℚ) (6957480987131,6961250107725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790)⟩,⟨powerIntervalFromScaled (300376075102312803/500000000000000000:ℚ) (4729295269084,4734585225450), powerIntervalFromScaled (660437199189027763/1000000000000000000:ℚ) (5435573709233,5440523013408)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3167112893464,3184174736033), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3445841935001,3463040121878)⟩,⟨powerIntervalFromScaled (320894454640778549/500000000000000000:ℚ) (5211539266107,5216612366687), powerIntervalFromScaled (1392459309063899/2000000000000000:ℚ) (5873911623189,5878579355288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (364256674206028549/500000000000000000:ℚ) (6278475252535,6282839681407), powerIntervalFromScaled (1561146754452099/2000000000000000:ℚ) (6948703026553,6952480495597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751)⟩,⟨powerIntervalFromScaled (297298053297128549/500000000000000000:ℚ) (4658252532969,4663568405150), powerIntervalFromScaled (1306544381005499/2000000000000000:ℚ) (5349139480977,5354138210988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3445841935001,3463040121878), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3737127417331,3754355484501)⟩,⟨powerIntervalFromScaled (159068373177792389/250000000000000000:ℚ) (5145858452738,5150965149903), powerIntervalFromScaled (689528880255939759/1000000000000000000:ℚ) (5791025725251,5795750556954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (181272716574542389/250000000000000000:ℚ) (6235179729152,6239578520786), powerIntervalFromScaled (776171936617239759/1000000000000000000:ℚ) (6891202239554,6895033985863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751), powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844)⟩,⟨powerIntervalFromScaled (146163439644217389/250000000000000000:ℚ) (4544242901963,4549596973617), powerIntervalFromScaled (642335531949739759/1000000000000000000:ℚ) (5218063251599,5223132947383)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3737127417331,3754355484501), powerIntervalFromScaled (263954041/403097600:ℚ) (4041036191315,4058182361838)⟩,⟨powerIntervalFromScaled (627200042078210653/1000000000000000000:ℚ) (5038387453519,5043546417947), powerIntervalFromScaled (339644894333374833/500000000000000000:ℚ) (5665101674533,5669909858907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (717936196125510653/1000000000000000000:ℚ) (6144980667104,6149449603808), powerIntervalFromScaled (384030465950074833/500000000000000000:ℚ) (6785640191102,6789569714382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555)⟩,⟨powerIntervalFromScaled (570944099506510653/1000000000000000000:ℚ) (4388521988742,4393921315728), powerIntervalFromScaled (313824872096774833/500000000000000000:ℚ) (5043696887538,5048853349517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4041036191315,4058182361838), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4357633000826,4374580330093)⟩,⟨powerIntervalFromScaled (153647760957914921/250000000000000000:ℚ) (4890248570268,4895473957131), powerIntervalFromScaled (665539171227234721/1000000000000000000:ℚ) (5497389928867,5502302624820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (609240392506834721/1000000000000000000:ℚ) (4827813837661,4833065224505)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4357633000826,4374580330093), powerIntervalFromScaled (12425395711/17131648000:ℚ) (5029139985034,5045318801078)⟩,⟨powerIntervalFromScaled (141075150350198941/250000000000000000:ℚ) (4313688515432,4319106674067), powerIntervalFromScaled (26422562863208621/40000000000000000:ℚ) (5437108203623,5442056611701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (164931432394798941/250000000000000000:ℚ) (5426971201114,5431925516912), powerIntervalFromScaled (30122689223664621/40000000000000000:ℚ) (6591878884675,6595981476987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253)⟩,⟨powerIntervalFromScaled (123217423495823941/250000000000000000:ℚ) (3535695791016,3541188055823), powerIntervalFromScaled (23975733447344621/40000000000000000:ℚ) (4713584584618,4718880410119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (5029139985034,5045318801078), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5752129122796,5767012896306)⟩,⟨powerIntervalFromScaled (129774165047213359/250000000000000000:ℚ) (3815592266560,3821084678287), powerIntervalFromScaled (152901565707802397/250000000000000000:ℚ) (4855388673621,4860628725000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284)⟩,⟨powerIntervalFromScaled (109120934622763359/250000000000000000:ℚ) (2957596969229,2962980873295), powerIntervalFromScaled (135011850293052397/250000000000000000:ℚ) (4044017674775,4049487371647)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5752129122796,5767012896306), powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613)⟩,⟨powerIntervalFromScaled (188875904834268081/500000000000000000:ℚ) (2391729045887,2396842641629), powerIntervalFromScaled (276238543860312769/500000000000000000:ℚ) (4181528455731,4186975117755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (234831960751362769/500000000000000000:ℚ) (3293795891654,3299261450621)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613), powerIntervalFromScaled (796751069/755808000:ℚ) (11189245246937,11195149681546)⟩,⟨powerIntervalFromScaled (40875159227/5000000000000:ℚ) (8559286295,8650022458), powerIntervalFromScaled (112778149281676059/250000000000000000:ℚ) (3104398191604,3109824410288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11189245246937,11195149681546), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13421068900552,13439621733325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158224963691234721/1000000000000000000:ℚ) (665806110838,668504671005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12545778536774,12559144204525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (121606707309771451/500000000000000000:ℚ) (1252329922609,1256220302071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281)⟩,⟨powerIntervalFromScaled (9831859907478549/500000000000000000:ℚ) (31086351351,31355460993), powerIntervalFromScaled (363159812286834721/1000000000000000000:ℚ) (2257204567885,2262226051064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13421068900552,13439621733325), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15869251386082,15903694309956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (324444868546627763/1000000000000000000:ℚ) (1912623993892,1917353022691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12545778536774,12559144204525), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247035859643527763/1000000000000000000:ℚ) (1281358924193,1285295510236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (6416549795309313/40000000000000000:ℚ) (679384380148,682117414501), powerIntervalFromScaled (569063238069327763/1000000000000000000:ℚ) (4367293940990,4372698804893)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15869251386082,15903694309956), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17175178592160,17218847690456)⟩,⟨powerIntervalFromScaled (8008849720416207/62500000000000000:ℚ) (488388359620,490594750628), powerIntervalFromScaled (338344699980912221/1000000000000000000:ℚ) (2034236016351,2039078068030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779)⟩,⟨powerIntervalFromScaled (3203267780653707/62500000000000000:ℚ) (127041259477,127872007784), powerIntervalFromScaled (267536174613212221/1000000000000000000:ℚ) (1440615264056,1444788406418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656)⟩,⟨powerIntervalFromScaled (23187903752509957/62500000000000000:ℚ) (2329234148298,2334306397875), powerIntervalFromScaled (604209529900912221/1000000000000000000:ℚ) (4769344910329,4774619553357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17175178592160,17218847690456), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18536018667001,18589801454273)⟩,⟨powerIntervalFromScaled (43858296018776073/250000000000000000:ℚ) (774880320180,777844768996), powerIntervalFromScaled (201048063024857383/500000000000000000:ℚ) (2621617174233,2626862336435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (26281857548626073/250000000000000000:ℚ) (365113430178,366922222039), powerIntervalFromScaled (169376343681657383/500000000000000000:ℚ) (2037841606141,2042686839626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656), powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385)⟩,⟨powerIntervalFromScaled (109823473252801073/250000000000000000:ℚ) (2985620378615,2991013184468), powerIntervalFromScaled (345075377030457383/500000000000000000:ℚ) (5798702202211,5803421819619)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18536018667001,18589801454273), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19237111399186,19296291441718)⟩,⟨powerIntervalFromScaled (66533682001993119/250000000000000000:ℚ) (1429539545017,1433697122930), powerIntervalFromScaled (24342973071645399/62500000000000000:ℚ) (2501710642693,2506891114987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013)⟩,⟨powerIntervalFromScaled (50816157106393119/250000000000000000:ℚ) (962073384792,965442043696), powerIntervalFromScaled (20637702573489149/62500000000000000:ℚ) (1962714244981,1967491185360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317)⟩,⟨powerIntervalFromScaled (137978827342443119/250000000000000000:ℚ) (4175281810761,4180729667235), powerIntervalFromScaled (43062024950389149/62500000000000000:ℚ) (5784405956535,5789135272567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19237111399186,19296291441718), powerIntervalFromScaled (71081958251/51394944000:ℚ) (19952027806874,20016836013939)⟩,⟨powerIntervalFromScaled (288352209025405591/1000000000000000000:ℚ) (1608296580686,1612690342033), powerIntervalFromScaled (416149032939309101/1000000000000000000:ℚ) (2757353833804,2762662356916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (229521613995705591/1000000000000000000:ℚ) (1150113674842,1153833179740), powerIntervalFromScaled (361142734891209101/1000000000000000000:ℚ) (2238805608193,2243813577465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148)⟩,⟨powerIntervalFromScaled (585440648207005591/1000000000000000000:ℚ) (4553233291405,4558584504448), powerIntervalFromScaled (727341741560209101/1000000000000000000:ℚ) (6263643267468,6268019518489)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (19952027806874,20016836013939), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20680798711808,20751468920903)⟩,⟨powerIntervalFromScaled (154713751372465411/500000000000000000:ℚ) (1783958276351,1788555121900), powerIntervalFromScaled (441686604159608923/1000000000000000000:ℚ) (3009547409889,3014947505268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (127425983897065411/500000000000000000:ℚ) (1341374231297,1345403252235), powerIntervalFromScaled (391178136855808923/1000000000000000000:ℚ) (2517683503785,2522873080344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170)⟩,⟨powerIntervalFromScaled (309028241040865411/500000000000000000:ℚ) (4930821978869,4936029830906), powerIntervalFromScaled (764805462086308923/1000000000000000000:ℚ) (6743417985995,6747385933965)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20680798711808,20751468920903), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21050389108505,21124078912515)⟩,⟨powerIntervalFromScaled (178072558200949953/500000000000000000:ℚ) (2193427249884,2198400919458), powerIntervalFromScaled (53559075458194063/125000000000000000:ℚ) (2878173583193,2883530090744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035)⟩,⟨powerIntervalFromScaled (153020501358749953/500000000000000000:ℚ) (1755341399259,1759906994206), powerIntervalFromScaled (47536968439694063/125000000000000000:ℚ) (2415435240903,2420563878784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014)⟩,⟨powerIntervalFromScaled (338273929229999953/500000000000000000:ℚ) (5631530869381,5636360573937), powerIntervalFromScaled (94705508876931563/125000000000000000:ℚ) (6650834403069,6654885223747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21050389108505,21124078912515), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21423454483548,21500223423086)⟩,⟨powerIntervalFromScaled (73261619169810311/200000000000000000:ℚ) (2286017885143,2291060081984), powerIntervalFromScaled (439888576810682341/1000000000000000000:ℚ) (2991561497127,2996956139617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (63704215072810311/200000000000000000:ℚ) (1861528587376,1866206722779), powerIntervalFromScaled (394098604371382341/1000000000000000000:ℚ) (2545353119467,2550558109562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631)⟩,⟨powerIntervalFromScaled (138537068858490311/200000000000000000:ℚ) (5830023036958,5834721222577), powerIntervalFromScaled (775172440065182341/1000000000000000000:ℚ) (6878166017062,6882009969477)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21423454483548,21500223423086), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21799998564780,21879906536170)⟩,⟨powerIntervalFromScaled (18809012247664253/50000000000000000:ℚ) (2377121482608,2382225634940), powerIntervalFromScaled (225507583701153021/500000000000000000:ℚ) (3103412986495,3108838956314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120)⟩,⟨powerIntervalFromScaled (16538235122759253/50000000000000000:ℚ) (1967620312793,1972401842337), powerIntervalFromScaled (203833728198653021/500000000000000000:ℚ) (2675168454087,2680439838063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647)⟩,⟨powerIntervalFromScaled (35429525214624253/50000000000000000:ℚ) (6027793876486,6032350991362), powerIntervalFromScaled (396235642425003021/500000000000000000:ℚ) (7104899905117,7108526368168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21799998564780,21879906536170), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22180025053497,22263132306575)⟩,⟨powerIntervalFromScaled (48220027881821907/125000000000000000:ℚ) (2466608829551,2471768757762), powerIntervalFromScaled (230925441029926631/500000000000000000:ℚ) (3213593015051,3219043956018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (42846329923896907/125000000000000000:ℚ) (2073459001327,2078335156383), powerIntervalFromScaled (210500457167076631/500000000000000000:ℚ) (2804723798857,2810052058883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700)⟩,⟨powerIntervalFromScaled (90532757881934407/125000000000000000:ℚ) (6224709500896,6229116535311), powerIntervalFromScaled (404769591636176631/500000000000000000:ℚ) (7330896096052,7334295036081)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22180025053497,22263132306575), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22563537624856,22649904760802)⟩,⟨powerIntervalFromScaled (395046716998829873/1000000000000000000:ℚ) (2554356651152,2559566559597), powerIntervalFromScaled (4723942582985551/10000000000000000:ℚ) (3321972069895,3327442068455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650)⟩,⟨powerIntervalFromScaled (354537668105029873/1000000000000000000:ℚ) (2178894853289,2183857243251), powerIntervalFromScaled (4340976187833551/10000000000000000:ℚ) (2933868502571,2939244559274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951)⟩,⟨powerIntervalFromScaled (739698772201029873/1000000000000000000:ℚ) (6420640058848,6424888538474), powerIntervalFromScaled (8263747436134551/10000000000000000:ℚ) (7556018533616,7559180497843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22563537624856,22649904760802), powerIntervalFromScaled (607290833/411159552:ℚ) (22950539928264,23040227897461)⟩,⟨powerIntervalFromScaled (6313100625937829/15625000000000000:ℚ) (2640247279784,2645501748006), powerIntervalFromScaled (482643863301039621/1000000000000000000:ℚ) (3428425877678,3433909453630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (11439518625103783/31250000000000000:ℚ) (2283785193486,2288825804744), powerIntervalFromScaled (446956239001639621/1000000000000000000:ℚ) (3062458202925,3067873412431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590)⟩,⟨powerIntervalFromScaled (23590606540672533/31250000000000000:ℚ) (6615459541128,6619541520134), powerIntervalFromScaled (842976603313939621/1000000000000000000:ℚ) (7780134896872,7783051006641)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (22950539928264,23040227897461), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23341035587767,23434105687694)⟩,⟨powerIntervalFromScaled (103183532730863689/250000000000000000:ℚ) (2724168362426,2729462335858), powerIntervalFromScaled (492598292762588921/1000000000000000000:ℚ) (3532835151320,3538327248143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (94337563742313689/250000000000000000:ℚ) (2387993909486,2393105103275), powerIntervalFromScaled (459575471765588921/1000000000000000000:ℚ) (3190354383205,3195800533407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331)⟩,⟨powerIntervalFromScaled (192465694218363689/250000000000000000:ℚ) (6809045604089,6812953658088), powerIntervalFromScaled (859343427826288921/1000000000000000000:ℚ) (8003116435778,8005778379652)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23341035587767,23434105687694), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23537594551725,23632378811469)⟩,⟨powerIntervalFromScaled (54567381163731747/125000000000000000:ℚ) (2958147724502,2963531807327), powerIntervalFromScaled (120584960847451091/250000000000000000:ℚ) (3425252874486,3430736117878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551)⟩,⟨powerIntervalFromScaled (50474999625581747/125000000000000000:ℚ) (2637957935253,2643211270523), powerIntervalFromScaled (112667593974501091/250000000000000000:ℚ) (3099927272401,3105352357970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326)⟩,⟨powerIntervalFromScaled (99999274751056747/125000000000000000:ℚ) (7204232161641,7207759922113), powerIntervalFromScaled (213078437568876091/250000000000000000:ℚ) (7907097576208,7909870118446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23537594551725,23632378811469), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23735028202420,23831542075573)⟩,⟨powerIntervalFromScaled (27549278070097683/62500000000000000:ℚ) (3000558737007,3005956127366), powerIntervalFromScaled (121742022199978937/250000000000000000:ℚ) (3473658527985,3479146369898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (25587025503903933/62500000000000000:ℚ) (2691818582407,2697097791410), powerIntervalFromScaled (114166489825078937/250000000000000000:ℚ) (3160718326126,3166157999730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891)⟩,⟨powerIntervalFromScaled (50464308039935183/62500000000000000:ℚ) (7302831885283,7306259650802), powerIntervalFromScaled (215046457132928937/250000000000000000:ℚ) (8014647668571,8017296214359)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23735028202420,23831542075573), powerIntervalFromScaled (123872864537/82231910400:ℚ) (23933336985892,24031595968850)⟩,⟨powerIntervalFromScaled (222481636370091349/500000000000000000:ℚ) (3042412805545,3047822450938), powerIntervalFromScaled (491521642957767079/1000000000000000000:ℚ) (3521494272598,3526985669395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294)⟩,⟨powerIntervalFromScaled (207461995506491349/500000000000000000:ℚ) (2745434309348,2750737675549), powerIntervalFromScaled (462600848302167079/1000000000000000000:ℚ) (3221264174540,3226716641779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693)⟩,⟨powerIntervalFromScaled (407401906572841349/500000000000000000:ℚ) (7401059958625,7404386131778), powerIntervalFromScaled (867998285142067079/1000000000000000000:ℚ) (8121841045433,8124363864478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (23933336985892,24031595968850), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24132521346662,24232540978502)⟩,⟨powerIntervalFromScaled (224531685247218809/500000000000000000:ℚ) (3083697566170,3089118457439), powerIntervalFromScaled (496000341179051681/1000000000000000000:ℚ) (3568747048488,3574241004257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (210197303735068809/500000000000000000:ℚ) (2798790210720,2804116064371), powerIntervalFromScaled (468474890525251681/1000000000000000000:ℚ) (3281549473090,3287012990417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458)⟩,⟨powerIntervalFromScaled (411059354826168809/500000000000000000:ℚ) (7498902249135,7502125295956), powerIntervalFromScaled (875750963974651681/1000000000000000000:ℚ) (8228662950762,8231058379979)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24132521346662,24232540978502), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24332581727746,24434377590101)⟩,⟨powerIntervalFromScaled (453088594105749013/1000000000000000000:ℚ) (3124400930186,3129832100841), powerIntervalFromScaled (250202010154675553/500000000000000000:ℚ) (3615404064723,3620899630602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637)⟩,⟨powerIntervalFromScaled (425804120386449013/1000000000000000000:ℚ) (2851871686852,2857218404659), powerIntervalFromScaled (237143967531475553/500000000000000000:ℚ) (3341559169990,3347032044363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985)⟩,⟨powerIntervalFromScaled (829373477648049013/1000000000000000000:ℚ) (7596344818264,7599463267765), powerIntervalFromScaled (441721855198875553/500000000000000000:ℚ) (8335098821082,8337365264128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24332581727746,24434377590101), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24533518570667,24637106287599)⟩,⟨powerIntervalFromScaled (91407759332649451/200000000000000000:ℚ) (3164511078855,3169951604391), powerIntervalFromScaled (126183129674010183/250000000000000000:ℚ) (3661452794270,3666949067758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (86230478805789451/200000000000000000:ℚ) (2904664434528,2910030439308), powerIntervalFromScaled (120009958113335183/250000000000000000:ℚ) (3401278497824,3406759086342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158)⟩,⟨powerIntervalFromScaled (167313595592469451/200000000000000000:ℚ) (7693373917753,7696386361449), powerIntervalFromScaled (222769092812985183/250000000000000000:ℚ) (8441134281882,8443270208698)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24533518570667,24637106287599), powerIntervalFromScaled (629023114433/411159552000:ℚ) (24735332315465,24840727553340)⟩,⟨powerIntervalFromScaled (92182766519987409/200000000000000000:ℚ) (3204016458399,3209465455610), powerIntervalFromScaled (508985676161523051/1000000000000000000:ℚ) (3706880969253,3712377093520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252)⟩,⟨powerIntervalFromScaled (87287858791007409/200000000000000000:ℚ) (2957154438275,2962538198598), powerIntervalFromScaled (485730434652723051/1000000000000000000:ℚ) (3460692965607,3466179675136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963)⟩,⟨powerIntervalFromScaled (168740414548287409/200000000000000000:ℚ) (7789975986097,7792881077526), powerIntervalFromScaled (898648794823823051/1000000000000000000:ℚ) (8546755144184,8548759090521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (24735332315465,24840727553340), powerIntervalFromScaled (21047927079/13705318400:ℚ) (24938023400703,25045241868075)⟩,⟨powerIntervalFromScaled (116178389417081097/250000000000000000:ℚ) (3242905775244,3248362401523), powerIntervalFromScaled (513163333977663109/1000000000000000000:ℚ) (3751676576450,3757171739640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (110416171747356097/250000000000000000:ℚ) (3009327962147,3014727991964), powerIntervalFromScaled (491359595010063109/1000000000000000000:ℚ) (3519788351281,3525279638064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499)⟩,⟨powerIntervalFromScaled (212693906356056097/250000000000000000:ℚ) (7886137645129,7888934099377), powerIntervalFromScaled (906160830820063109/1000000000000000000:ℚ) (8651947401228,8653817968183)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (24938023400703,25045241868075), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25141592263488,25250649710967)⟩,⟨powerIntervalFromScaled (93687565783421913/200000000000000000:ℚ) (3281167991516,3286631444150), powerIntervalFromScaled (517265334839111177/1000000000000000000:ℚ) (3795827853003,3801321287524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994)⟩,⟨powerIntervalFromScaled (89365688240261913/200000000000000000:ℚ) (3061171541956,3066586400215), powerIntervalFromScaled (496927168241811177/1000000000000000000:ℚ) (3578550694592,3584045063859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992)⟩,⟨powerIntervalFromScaled (171557700143901913/200000000000000000:ℚ) (7981845696749,7984532289966), powerIntervalFromScaled (913612330341611177/1000000000000000000:ℚ) (8756697225285,8758433078824)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25141592263488,25250649710967), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25346039339470,25456951559608)⟩,⟨powerIntervalFromScaled (9441730093398879/20000000000000000:ℚ) (3318792320789,3324261836250), powerIntervalFromScaled (104258304567948499/200000000000000000:ℚ) (3839323282364,3844814264174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (9038608517648879/20000000000000000:ℚ) (3112671977928,3118100268178), powerIntervalFromScaled (100486602081588499/200000000000000000:ℚ) (3636966290363,3642462295917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811)⟩,⟨powerIntervalFromScaled (17294811291680879/20000000000000000:ℚ) (8077087119783,8079662688695), powerIntervalFromScaled (184200629172008499/200000000000000000:ℚ) (8860990964601,8862590835084)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25346039339470,25456951559608), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25551365062860,25664147890027)⟩,⟨powerIntervalFromScaled (475659444501761289/1000000000000000000:ℚ) (3355768224018,3361243077242), powerIntervalFromScaled (525241743447633171/1000000000000000000:ℚ) (3882151590421,3887639438314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431)⟩,⟨powerIntervalFromScaled (456970511525661289/1000000000000000000:ℚ) (3163816327754,3169256697743), powerIntervalFromScaled (507876978888033171/1000000000000000000:ℚ) (3695021682091,3700517925896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477)⟩,⟨powerIntervalFromScaled (871631684199961289/1000000000000000000:ℚ) (8171849066935,8174312508361), powerIntervalFromScaled (928333131192633171/1000000000000000000:ℚ) (8964815140435,8966277822139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25551365062860,25664147890027), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25757569866437,25872239176702)⟩,⟨powerIntervalFromScaled (14973640913077343/31250000000000000:ℚ) (3392085405713,3397564909377), powerIntervalFromScaled (264557921741007423/500000000000000000:ℚ) (3924301741834,3929785816706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (7217946403187109/15625000000000000:ℚ) (3214591900010,3220043041265), powerIntervalFromScaled (256629466179257423/500000000000000000:ℚ) (3752703655890,3758198787643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679)⟩,⟨powerIntervalFromScaled (857872781205249/976562500000000:ℚ) (8266118861883,8268469132243), powerIntervalFromScaled (467801070739857423/500000000000000000:ℚ) (9068156444227,9069480794863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25757569866437,25872239176702), powerIntervalFromScaled (128702260411/82231910400:ℚ) (25964654181559,26081225892571)⟩,⟨powerIntervalFromScaled (482577560835800867/1000000000000000000:ℚ) (3427733810295,3433217314086), powerIntervalFromScaled (532913671089903821/1000000000000000000:ℚ) (3965762936536,3971242640661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370)⟩,⟨powerIntervalFromScaled (466864473549800867/1000000000000000000:ℚ) (3264986247912,3270446895318), powerIntervalFromScaled (518578730769803821/1000000000000000000:ℚ) (3809999234719,3815491951421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30024810229218,30180189513287)⟩,⟨powerIntervalFromScaled (885230565417500867/1000000000000000000:ℚ) (8359883996467,8362120111293), powerIntervalFromScaled (942810033161503821/1000000000000000000:ℚ) (9171001734850,9172186675086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (25964654181559,26081225892571), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26172618438172,26291108509041)⟩,⟨powerIntervalFromScaled (15185076954959551/31250000000000000:ℚ) (3462703618640,3468190508519), powerIntervalFromScaled (268317537861828937/500000000000000000:ℚ) (4006524606419,4011999382707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (3685297630746919/7812500000000000:ℚ) (3314987163407,3320456094770), powerIntervalFromScaled (261918117662228937/500000000000000000:ℚ) (3866895672912,3872384718423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30024810229218,30180189513287), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363)⟩,⟨powerIntervalFromScaled (13936532301946963/15625000000000000:ℚ) (8453132127983,8455253161423), powerIntervalFromScaled (474978331977928937/500000000000000000:ℚ) (9273338035977,9274382548946)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26172618438172,26291108509041), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26381463064823,26501887496003)⟩,⟨powerIntervalFromScaled (97838215752401667/200000000000000000:ℚ) (3496985244806,3502474942265), powerIntervalFromScaled (540279908120035229/1000000000000000000:ℚ) (4046576412189,4052045743445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368)⟩,⟨powerIntervalFromScaled (95301862890861667/200000000000000000:ℚ) (3364582671553,3370058707165), powerIntervalFromScaled (529031308456535229/1000000000000000000:ℚ) (3923380450978,3928864615569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30509315846212,30669507343175)⟩,⟨powerIntervalFromScaled (179716821110821667/200000000000000000:ℚ) (8545851076575,8547856160899), powerIntervalFromScaled (957041892837235229/1000000000000000000:ℚ) (9375152533539,9376055664354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26381463064823,26501887496003), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26591188488665,26713563321837)⟩,⟨powerIntervalFromScaled (2461916374853527/5000000000000000:ℚ) (3530569332932,3536061294246), powerIntervalFromScaled (543848020277351373/1000000000000000000:ℚ) (4085908240355,4091371648528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2406190014501027/5000000000000000:ℚ) (3413761025191,3419243027373), powerIntervalFromScaled (534163813809151373/1000000000000000000:ℚ) (3979441270626,3984919390529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30509315846212,30669507343175), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208)⟩,⟨powerIntervalFromScaled (4525842765548027/5000000000000000:ℚ) (8638028822725,8639917147829), powerIntervalFromScaled (964065580014451373/1000000000000000000:ℚ) (9476432573256,9477193428523)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26591188488665,26713563321837), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27013283429637,27139607356169)⟩,⟨powerIntervalFromScaled (477477210461513659/1000000000000000000:ℚ) (3374630222000,3380107563363), powerIntervalFromScaled (14217158892760739/25000000000000000:ℚ) (4363044273949,4368450227816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (467882331971113659/1000000000000000000:ℚ) (3275451863054,3280914338396), powerIntervalFromScaled (14054335983328239/25000000000000000:ℚ) (4289814863314,4295238623596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048)⟩,⟨powerIntervalFromScaled (893669576721513659/1000000000000000000:ℚ) (8477257295648,8479348304789), powerIntervalFromScaled (24896515844958239/25000000000000000:ℚ) (9939231841987,9939322289304)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27013283429637,27139607356169), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27438906650855,27569244329315)⟩,⟨powerIntervalFromScaled (483148173113190817/1000000000000000000:ℚ) (3433691341326,3439175459474), powerIntervalFromScaled (575617357340404643/1000000000000000000:ℚ) (4441408097665,4446792965414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (476695828057690817/1000000000000000000:ℚ) (3366518090353,3371994380966), powerIntervalFromScaled (572332479344704643/1000000000000000000:ℚ) (4404212801947,4409607937744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600)⟩,⟨powerIntervalFromScaled (906199255627790817/1000000000000000000:ℚ) (8652486526071,8654356404507), powerIntervalFromScaled (1009809165768904643/1000000000000000000:ℚ) (10144258173504,10144475414742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27438906650855,27569244329315), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (244255332542637231/500000000000000000:ℚ) (3489840097538,3495329251383), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (242628292550837231/500000000000000000:ℚ) (3455733059221,3461219316397), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (459239949886687231/500000000000000000:ℚ) (8825340434188,8826986994476), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T7Pack4Fast.wy smallRowParametersB3T7Pack4Fast.wz smallRowParametersB3T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6122603273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4392875273129/8000000000000:ℚ)):ℝ)*|v|^p+(((90681/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6756022273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3746206273129/8000000000000:ℚ)):ℝ)*|v|^p+(((97947/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6258473273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5474537273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-67447/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
