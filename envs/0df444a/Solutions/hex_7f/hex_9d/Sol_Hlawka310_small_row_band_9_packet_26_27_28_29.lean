-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_26_27_28_29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:11:59.753545+00:00
-- url     : https://prove2.me/submissions/1ea89db4-3151-47ce-9d3d-67addc87aabc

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

def smallRowParametersB9T26Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7904588273129/8000000000000:ℚ),(6827972273129/8000000000000:ℚ),(-442761/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574)⟩,⟨powerIntervalFromScaled (205155848718666113/250000000000000000:ℚ) (7497909472465,7500986627486), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (179945998769341113/250000000000000000:ℚ) (6194378003986,6198606796319), powerIntervalFromScaled (112471391713690071/125000000000000000:ℚ) (8574085095967,8575964817677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356)⟩,⟨powerIntervalFromScaled (188144725199116113/250000000000000000:ℚ) (6609720665195,6613621378578), powerIntervalFromScaled (116463399811577571/125000000000000000:ℚ) (9020940180332,9022264709578)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574), powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079)⟩,⟨powerIntervalFromScaled (909508617036678621/1000000000000000000:ℚ) (8709578663484,8711293466068), powerIntervalFromScaled (98125461971653903/100000000000000000:ℚ) (9728123436838,9728505528647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (797983173271078621/1000000000000000000:ℚ) (7198500081058,7201872538394), powerIntervalFromScaled (88098612795823903/100000000000000000:ℚ) (8314589098341,8316776122840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397)⟩,⟨powerIntervalFromScaled (829053225004878621/1000000000000000000:ℚ) (7610364058389,7613325867391), powerIntervalFromScaled (91364060537053903/100000000000000000:ℚ) (8767274682230,8768918345372)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358)⟩,⟨powerIntervalFromScaled (234377999892594511/250000000000000000:ℚ) (9102923006607,9104142209620), powerIntervalFromScaled (243218846414565939/250000000000000000:ℚ) (9607356125147,9607904491464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604)⟩,⟨powerIntervalFromScaled (205264632061444511/250000000000000000:ℚ) (7503701329404,7506772601983), powerIntervalFromScaled (215461801266190939/250000000000000000:ℚ) (8052790228056,8055275598960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397), powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067)⟩,⟨powerIntervalFromScaled (212682564124869511/250000000000000000:ℚ) (7901933602547,7904585413027), powerIntervalFromScaled (223204377841365939/250000000000000000:ℚ) (8477736505816,8479731649319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (58688300142049301/62500000000000000:ℚ) (9124157057789,9125348808967), powerIntervalFromScaled (973444661697015623/1000000000000000000:ℚ) (9615545941365,9616083099777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (51120112543461801/62500000000000000:ℚ) (7461981208427,7465094711157), powerIntervalFromScaled (857446014871215623/1000000000000000000:ℚ) (7992959305567,7995511173260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630)⟩,⟨powerIntervalFromScaled (52864353497424301/62500000000000000:ℚ) (7835717254932,7838440831685), powerIntervalFromScaled (887037207734515623/1000000000000000000:ℚ) (8397905562996,8399995160994)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284)⟩,⟨powerIntervalFromScaled (468437203304673787/500000000000000000:ℚ) (9093906741577,9095137579701), powerIntervalFromScaled (242610381071635907/250000000000000000:ℚ) (9572366375019,9572962513423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411)⟩,⟨powerIntervalFromScaled (405722874298323787/500000000000000000:ℚ) (7376077412136,7379276821052), powerIntervalFromScaled (212439968101660907/250000000000000000:ℚ) (7888808019742,7891474118897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078)⟩,⟨powerIntervalFromScaled (418609200564973787/500000000000000000:ℚ) (7719787120630,7722634422190), powerIntervalFromScaled (219401294780760907/250000000000000000:ℚ) (8268150838814,8270391651153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (116391206856167291/125000000000000000:ℚ) (9012796096155,9014131030655), powerIntervalFromScaled (963905044092973797/1000000000000000000:ℚ) (9478594787656,9479318054682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (100208990362154791/125000000000000000:ℚ) (7247021305392,7250347091744), powerIntervalFromScaled (838837715373073797/1000000000000000000:ℚ) (7741545970401,7744370237925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441)⟩,⟨powerIntervalFromScaled (103116570608254791/125000000000000000:ℚ) (7555328569030,7558347126314), powerIntervalFromScaled (864564250532673797/1000000000000000000:ℚ) (8089796205815,8092240130845)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (112436174660173919/125000000000000000:ℚ) (8570174758349,8572059194605), powerIntervalFromScaled (120156307651007871/125000000000000000:ℚ) (9440595166091,9441369575083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (95366407447536419/125000000000000000:ℚ) (6742574896442,6746362708509), powerIntervalFromScaled (104012994422795371/125000000000000000:ℚ) (7651190157270,7654109503367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441), powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810)⟩,⟨powerIntervalFromScaled (97502109391523919/125000000000000000:ℚ) (6963641708992,6967233430361), powerIntervalFromScaled (106916629580432871/125000000000000000:ℚ) (7964284671406,7966868182754)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (405260588753012769/500000000000000000:ℚ) (7363838583905,7367050116471)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224)⟩,⟨powerIntervalFromScaled (13602493773/19531250000:ℚ) (5904023592947,5908458331468), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176)⟩,⟨powerIntervalFromScaled (340778187989/625000000000:ℚ) (4133462884116,4138669621334), powerIntervalFromScaled (345589013298982093/500000000000000000:ℚ) (5839065034832,5843543099216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6046842993208,6060685435729)⟩,⟨powerIntervalFromScaled (5216214564271/10000000000000:ℚ) (3875198986321,3880437123591), powerIntervalFromScaled (345589013298982093/500000000000000000:ℚ) (5839065034832,5843543099216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (69419055277267129/125000000000000000:ℚ) (4245544358852,4250730227600), powerIntervalFromScaled (376130341693026213/500000000000000000:ℚ) (6605650053818,6609554166820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (50713436022442129/125000000000000000:ℚ) (2687292009878,2692328412015), powerIntervalFromScaled (300420420095426213/500000000000000000:ℚ) (4761418556296,4766455645144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6046842993208,6060685435729), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (43960687131029629/125000000000000000:ℚ) (2182323112749,2187061680485), powerIntervalFromScaled (288582831170726213/500000000000000000:ℚ) (4490609319492,4495735022542)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136)⟩,⟨powerIntervalFromScaled (418992527751484377/1000000000000000000:ℚ) (2816422005904,2821511721120), powerIntervalFromScaled (676778955964121379/1000000000000000000:ℚ) (5662722956115,5667313414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858)⟩,⟨powerIntervalFromScaled (277218177079284377/1000000000000000000:ℚ) (1543129557234,1547244121297), powerIntervalFromScaled (526738378017021379/1000000000000000000:ℚ) (3930695250742,3935928655331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9952680584729,9952895165599)⟩,⟨powerIntervalFromScaled (185814808905184377/1000000000000000000:ℚ) (861642368618,864657486830), powerIntervalFromScaled (472537525047421379/1000000000000000000:ℚ) (3355653266529,3360878429627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (36467330921959929/125000000000000000:ℚ) (1662260067423,1666515678007), powerIntervalFromScaled (153414466573183887/250000000000000000:ℚ) (4910084908879,4915063939542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (20493315717422429/125000000000000000:ℚ) (717990595252,720690306011), powerIntervalFromScaled (117838926671758887/250000000000000000:ℚ) (3343435553774,3348659096879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9952680584729,9952895165599), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (3409812456309929/125000000000000000:ℚ) (52672418054,53067641796), powerIntervalFromScaled (94889204498758887/250000000000000000:ℚ) (2438741369764,2443649858425)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (175108133525803791/1000000000000000000:ℚ) (790285639113,793148752881), powerIntervalFromScaled (282213805341420487/500000000000000000:ℚ) (4346977179006,4352140524909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (68375303795103791/1000000000000000000:ℚ) (200858309275,201979841729), powerIntervalFromScaled (218465612776320487/500000000000000000:ℚ) (2993768011565,2998917263526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150488547246620487/500000000000000000:ℚ) (1739485702096,1743826179436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (35673801441552573/500000000000000000:ℚ) (213701873674,214876142271), powerIntervalFromScaled (132811980401309229/250000000000000000:ℚ) (3979808686238,3985036970790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106277084035509229/250000000000000000:ℚ) (2876502429858,2881614049027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128020067017047427/500000000000000000:ℚ) (1374450398014,1378342532304)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (16140027423578451/125000000000000000:ℚ) (507055571489,509214468548), powerIntervalFromScaled (388511021081258589/1000000000000000000:ℚ) (2522994392267,2527950112307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (8437572750390951/125000000000000000:ℚ) (197126376967,198232368865), powerIntervalFromScaled (310548419941758589/1000000000000000000:ℚ) (1820643460776,1825067857875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26787217185309049/125000000000000000:ℚ) (1060586668780,1063982954327)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496)⟩,⟨powerIntervalFromScaled (85870735259029471/500000000000000000:ℚ) (768250960607,771065313590), powerIntervalFromScaled (310975297639204049/1000000000000000000:ℚ) (1824290008119,1828718052971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (59614882768329471/500000000000000000:ℚ) (451484182035,453481473351), powerIntervalFromScaled (249771504866704049/1000000000000000000:ℚ) (1325709351834,1329531862554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270)⟩,⟨powerIntervalFromScaled (29998783113995951/1000000000000000000:ℚ) (60494678293,60936571982), powerIntervalFromScaled (89869508929670529/500000000000000000:ℚ) (820911636493,823841070733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (39778092348474781/250000000000000000:ℚ) (687361488019,689988891605), powerIntervalFromScaled (303219518562709063/1000000000000000000:ℚ) (1758395585780,1762756090134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (29042487582849781/250000000000000000:ℚ) (434706362923,436652993373), powerIntervalFromScaled (251071915266109063/1000000000000000000:ℚ) (1335775142054,1339612237606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660)⟩,⟨powerIntervalFromScaled (45692289278290937/1000000000000000000:ℚ) (111660365327,112377821157), powerIntervalFromScaled (50115403621025219/250000000000000000:ℚ) (962329989285,965545377711)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387)⟩,⟨powerIntervalFromScaled (147518592546838327/1000000000000000000:ℚ) (615637027902,618087318334), powerIntervalFromScaled (29652075616678451/100000000000000000:ℚ) (1702097241554,1706397255501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (114609437713638327/1000000000000000000:ℚ) (426226695975,428147372041), powerIntervalFromScaled (25388389234948451/100000000000000000:ℚ) (1357622575531,1361490955607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929)⟩,⟨powerIntervalFromScaled (6035773662711549/100000000000000000:ℚ) (167490430364,168469252249), powerIntervalFromScaled (220179383807361673/1000000000000000000:ℚ) (1103251855598,1106722569153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (136973743396834057/1000000000000000000:ℚ) (552596071188,554880860929), powerIntervalFromScaled (290891160483141889/1000000000000000000:ℚ) (1655231023128,1659478658558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (114564404705934057/1000000000000000000:ℚ) (425982769566,427902695482), powerIntervalFromScaled (258222042229141889/1000000000000000000:ℚ) (1391544524521,1395460487954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440)⟩,⟨powerIntervalFromScaled (73982532947658111/1000000000000000000:ℚ) (225294107878,226515024026), powerIntervalFromScaled (238878270956265943/1000000000000000000:ℚ) (1242335921293,1246033355348)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504)⟩,⟨powerIntervalFromScaled (41903983257705897/250000000000000000:ℚ) (741517442800,744271422443), powerIntervalFromScaled (12477062655154509/50000000000000000:ℚ) (1323929583264,1327749503864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (37658062534980897/250000000000000000:ℚ) (634655485796,637153848603), powerIntervalFromScaled (11364964704234509/50000000000000000:ℚ) (1155599270674,1159158093586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440), powerIntervalFromScaled (75321378173/51394944000:ℚ) (23095922562965,23184369693549)⟩,⟨powerIntervalFromScaled (6167786464265491/50000000000000000:ℚ) (474420648993,476485761638), powerIntervalFromScaled (53081057593419103/250000000000000000:ℚ) (1046389615212,1049760595971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (163725605477465233/1000000000000000000:ℚ) (716581744491,719278170896), powerIntervalFromScaled (61740656972766729/250000000000000000:ℚ) (1304048978875,1307839733846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (152285159308665233/1000000000000000000:ℚ) (644824998751,647348731083), powerIntervalFromScaled (57526817053466729/250000000000000000:ℚ) (1176452307543,1180045278091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (23095922562965,23184369693549), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278)⟩,⟨powerIntervalFromScaled (32489100602483271/250000000000000000:ℚ) (511845732529,514018137891), powerIntervalFromScaled (220310055717034767/1000000000000000000:ℚ) (1104205717837,1107678068112)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954)⟩,⟨powerIntervalFromScaled (160106347486724823/1000000000000000000:ℚ) (693625072089,696267418118), powerIntervalFromScaled (122328142899574739/500000000000000000:ℚ) (1286347709432,1290112132147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (154327027160424823/1000000000000000000:ℚ) (657457307324,660012234380), powerIntervalFromScaled (116651630371874739/500000000000000000:ℚ) (1200328653492,1203960075164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23977400635018,24073340356203)⟩,⟨powerIntervalFromScaled (68145830282775261/500000000000000000:ℚ) (548592388286,550866331904), powerIntervalFromScaled (228032107838175177/1000000000000000000:ℚ) (1161030132093,1164597899579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (121311808748162769/500000000000000000:ℚ) (1270809919101,1274550941611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (118444475253412769/500000000000000000:ℚ) (1227294601573,1230968635528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23977400635018,24073340356203), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (71180031750787231/500000000000000000:ℚ) (584530840758,586900683586), powerIntervalFromScaled (47097763825731943/200000000000000000:ℚ) (1216742661840,1220400123091)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T26Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T26Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (843204942349696209/1000000000000000000:ℚ) (7800324336896,7803085946820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (873761877487896209/1000000000000000000:ℚ) (8215461170564,8217762561878)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (140977144471291113/250000000000000000:ℚ) (4341155754422,4346320484916), powerIntervalFromScaled (95138467036052571/125000000000000000:ℚ) (6719113109206,6722921132493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (179945998769341113/250000000000000000:ℚ) (6194378003986,6198606796319), powerIntervalFromScaled (112471391713690071/125000000000000000:ℚ) (8574085095967,8575964817677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571)⟩,⟨powerIntervalFromScaled (153021615643741113/250000000000000000:ℚ) (4891781037989,4896767566879), powerIntervalFromScaled (101834665929552571/125000000000000000:ℚ) (7418904812904,7422061570215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (635372700734678621/1000000000000000000:ℚ) (5165201283087,5170065846299), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (797983173271078621/1000000000000000000:ℚ) (7198500081058,7201872538394), powerIntervalFromScaled (88098612795823903/100000000000000000:ℚ) (8314589098341,8316776122840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571), powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777)⟩,⟨powerIntervalFromScaled (678879805166878621/1000000000000000000:ℚ) (5688345805745,5692920412911), powerIntervalFromScaled (77355961718843903/100000000000000000:ℚ) (6879830080940,6883497338263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (163875631480869511/250000000000000000:ℚ) (5405282216121,5410022645228), powerIntervalFromScaled (174863319400690939/250000000000000000:ℚ) (5941174052206,5945583554050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604)⟩,⟨powerIntervalFromScaled (205264632061444511/250000000000000000:ℚ) (7503701329404,7506772601983), powerIntervalFromScaled (215461801266190939/250000000000000000:ℚ) (8052790228056,8055275598960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116)⟩,⟨powerIntervalFromScaled (174046190548644511/250000000000000000:ℚ) (5900777277911,5905214205902), powerIntervalFromScaled (185735880793240939/250000000000000000:ℚ) (6486814953332,6490816729694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (40606754955936801/62500000000000000:ℚ) (5335823979847,5340601914186), powerIntervalFromScaled (692052733747415623/1000000000000000000:ℚ) (5849831870128,5854302824120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (51120112543461801/62500000000000000:ℚ) (7461981208427,7465094711157), powerIntervalFromScaled (857446014871215623/1000000000000000000:ℚ) (7992959305567,7995511173260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (42952161277480551/62500000000000000:ℚ) (5790602156458,5795111874846), powerIntervalFromScaled (732732254830515623/1000000000000000000:ℚ) (6357355551742,6361460193227)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (320433350112373787/500000000000000000:ℚ) (5230386494011,5235218894637), powerIntervalFromScaled (170413681948660907/250000000000000000:ℚ) (5722245466395,5726798849623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411)⟩,⟨powerIntervalFromScaled (405722874298323787/500000000000000000:ℚ) (7376077412136,7379276821052), powerIntervalFromScaled (212439968101660907/250000000000000000:ℚ) (7888808019742,7891474118897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708)⟩,⟨powerIntervalFromScaled (337451670233473787/500000000000000000:ℚ) (5639877815788,5644482267715), powerIntervalFromScaled (179797598232135907/250000000000000000:ℚ) (6186938298228,6191172613370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (78628040220729791/125000000000000000:ℚ) (5090199002254,5095099121279), powerIntervalFromScaled (668313038858173797/1000000000000000000:ℚ) (5559837470533,5564489907266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (100208990362154791/125000000000000000:ℚ) (7247021305392,7250347091744), powerIntervalFromScaled (838837715373073797/1000000000000000000:ℚ) (7741545970401,7744370237925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554)⟩,⟨powerIntervalFromScaled (82404228506842291/125000000000000000:ℚ) (5450158248679,5454873769207), powerIntervalFromScaled (702368260070073797/1000000000000000000:ℚ) (5977274184998,5981658846751)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817)⟩,⟨powerIntervalFromScaled (76779042328936419/125000000000000000:ℚ) (4916781768319,4921758031293), powerIntervalFromScaled (652088669908039909/1000000000000000000:ℚ) (5364326117229,5369088816158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (10038546567/17131648000:ℚ) (3085444437353,3101980140861)⟩,⟨powerIntervalFromScaled (98580939890886419/125000000000000000:ℚ) (7076158083818,7079646143865), powerIntervalFromScaled (824735913617739909/1000000000000000000:ℚ) (7552705229249,7555726477299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554), powerIntervalFromScaled (36000753653/51394944000:ℚ) (4569415281598,4585711386601)⟩,⟨powerIntervalFromScaled (80034299319136419/125000000000000000:ℚ) (5223346587861,5228182517986), powerIntervalFromScaled (682323519604939909/1000000000000000000:ℚ) (5730425155586,5734973374772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (298274550776568773/500000000000000000:ℚ) (4711959365638,4717014313925), powerIntervalFromScaled (79131523018707871/125000000000000000:ℚ) (5137745905464,5142623665432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/17131648000:ℚ) (3085444437353,3101980140861), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (386213428639568773/500000000000000000:ℚ) (6865160317795,6868840647393), powerIntervalFromScaled (100940073560545371/125000000000000000:ℚ) (7324162801223,7327413436850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/51394944000:ℚ) (4569415281598,4585711386601), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449)⟩,⟨powerIntervalFromScaled (309040222183568773/500000000000000000:ℚ) (4961714400831,4966671758836), powerIntervalFromScaled (82390438007482871/125000000000000000:ℚ) (5448829724139,5453545989649)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (308730477243862769/500000000000000000:ℚ) (4954472240525,4959432684914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (319511228716412769/500000000000000000:ℚ) (5208476353772,5213319694741)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840)⟩,⟨powerIntervalFromScaled (46135504177/125000000000:ℚ) (2341345788448,2346194496122), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176)⟩,⟨powerIntervalFromScaled (340778187989/625000000000:ℚ) (4133462884116,4138669621334), powerIntervalFromScaled (345589013298982093/500000000000000000:ℚ) (5839065034832,5843543099216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7849794667569,7858437683097)⟩,⟨powerIntervalFromScaled (3418462316903/10000000000000:ℚ) (2093958870494,2098629167367), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (29669163308779629/125000000000000000:ℚ) (1230800472052,1234479983559), powerIntervalFromScaled (212100193982876213/500000000000000000:ℚ) (2867557831470,2872666303886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (50713436022442129/125000000000000000:ℚ) (2687292009878,2692328412015), powerIntervalFromScaled (300420420095426213/500000000000000000:ℚ) (4761418556296,4766455645144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7849794667569,7858437683097), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (22127294859704629/125000000000000000:ℚ) (802874520179,805765096606), powerIntervalFromScaled (198435247452676213/500000000000000000:ℚ) (2602456208900,2607452795910)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (121936461063184377/1000000000000000000:ℚ) (466490696336,468532543962), powerIntervalFromScaled (357772088108821379/1000000000000000000:ℚ) (2237555349428,2242333985137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858)⟩,⟨powerIntervalFromScaled (277218177079284377/1000000000000000000:ℚ) (1543129557234,1547244121297), powerIntervalFromScaled (526738378017021379/1000000000000000000:ℚ) (3930695250742,3935928655331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045)⟩,⟨powerIntervalFromScaled (22005255560584377/1000000000000000000:ℚ) (38520255934,38826597478), powerIntervalFromScaled (297181135224921379/1000000000000000000:ℚ) (1707621701252,1711927767155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (3409812456309929/125000000000000000:ℚ) (52672418054,53067641796), powerIntervalFromScaled (78983431189908887/250000000000000000:ℚ) (1866813809822,1871283630412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (20493315717422429/125000000000000000:ℚ) (717990595252,720690306011), powerIntervalFromScaled (117838926671758887/250000000000000000:ℚ) (3343435553774,3348659096879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54125855616533887/250000000000000000:ℚ) (1076524752331,1079949122825)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (51292731546603791/1000000000000000000:ℚ) (132141801657,132958947156), powerIntervalFromScaled (217963826049905197/1000000000000000000:ℚ) (1087118416905,1090561268142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282)⟩,⟨powerIntervalFromScaled (176235452752503791/1000000000000000000:ℚ) (797707424324,800586763083), powerIntervalFromScaled (353917957109305197/1000000000000000000:ℚ) (2202531101960,2207284558091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (119341714664296209/1000000000000000000:ℚ) (452101797561,454100936564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (7312838437639683/250000000000000000:ℚ) (58311740155,58740764264), powerIntervalFromScaled (105206082001070487/500000000000000000:ℚ) (1032691901405,1036038206810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (35242766938589683/250000000000000000:ℚ) (576241948307,578589960197), powerIntervalFromScaled (167328449123970487/500000000000000000:ℚ) (2030121619354,2034739298767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42032800663160317/250000000000000000:ℚ) (744840147254,747601704603)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (31775416254402573/500000000000000000:ℚ) (180551567949,181587289469), powerIntervalFromScaled (80885270106388719/500000000000000000:ℚ) (704151812355,706819089430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13586779397516,13605808750453)⟩,⟨powerIntervalFromScaled (84045973230252573/500000000000000000:ℚ) (744586840748,747347821157), powerIntervalFromScaled (136413514369788719/500000000000000000:ℚ) (1507654152231,1511724223185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070)⟩,⟨powerIntervalFromScaled (17172351328811281/500000000000000000:ℚ) (73672019331,74189333627), powerIntervalFromScaled (73905177150597427/500000000000000000:ℚ) (617411417139,619866227746)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (5942893989241673/100000000000000000:ℚ) (163749397529,164711658176), powerIntervalFromScaled (161492434551217303/1000000000000000000:ℚ) (702389216607,705052334991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13586779397516,13605808750453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497)⟩,⟨powerIntervalFromScaled (15641056281151673/100000000000000000:ℚ) (670426305275,673012897849), powerIntervalFromScaled (265395115420017303/1000000000000000000:ℚ) (1448205972860,1452198799393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476)⟩,⟨powerIntervalFromScaled (48477304778482697/1000000000000000000:ℚ) (121710408489,122477397826), powerIntervalFromScaled (16631627198638327/100000000000000000:ℚ) (733157329645,735892149079)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (57078858480630427/1000000000000000000:ℚ) (154403013341,155323357430), powerIntervalFromScaled (815011373203981/5000000000000000:ℚ) (711975000759,714660660131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593)⟩,⟨powerIntervalFromScaled (146118029161530427/1000000000000000000:ℚ) (607141638769,609570185992), powerIntervalFromScaled (1296876879279481/5000000000000000:ℚ) (1400607015777,1404535490519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476), powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605)⟩,⟨powerIntervalFromScaled (306103348403519/5000000000000000:ℚ) (170989820634,171984025714), powerIntervalFromScaled (183457496139669573/1000000000000000000:ℚ) (845766121217,848748175375)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321)⟩,⟨powerIntervalFromScaled (82316654843634571/1000000000000000000:ℚ) (263194387329,264562071939), powerIntervalFromScaled (17407219044378977/125000000000000000:ℚ) (566068941500,568389927063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593), powerIntervalFromScaled (41269580331/34263296000:ℚ) (15029827724471,15057816895402)⟩,⟨powerIntervalFromScaled (167240352435534571/1000000000000000000:ℚ) (739098456197,741846905769), powerIntervalFromScaled (28465445318103977/125000000000000000:ℚ) (1158742539052,1162306543324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549)⟩,⟨powerIntervalFromScaled (12452339477871023/125000000000000000:ℚ) (347506051871,349173572064), powerIntervalFromScaled (165768471279165429/1000000000000000000:ℚ) (729642496676,732369220040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (82944665074573157/1000000000000000000:ℚ) (266124315439,267503005555), powerIntervalFromScaled (35230372911434229/250000000000000000:ℚ) (575946787282,578294018662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41269580331/34263296000:ℚ) (15029827724471,15057816895402), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (163656390076973157/1000000000000000000:ℚ) (716140523144,718835920148), powerIntervalFromScaled (56322854597934229/250000000000000000:ℚ) (1140759937685,1144294134101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549), powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316)⟩,⟨powerIntervalFromScaled (26358088556365771/250000000000000000:ℚ) (377435952815,379202448788), powerIntervalFromScaled (172791645866326843/1000000000000000000:ℚ) (775103342260,777932954453)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454)⟩,⟨powerIntervalFromScaled (10503688501403451/125000000000000000:ℚ) (271209437709,272607119520), powerIntervalFromScaled (143041792720956617/1000000000000000000:ℚ) (588612642336,590993173785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15629261957271,15661163880615)⟩,⟨powerIntervalFromScaled (20054064074390951/125000000000000000:ℚ) (695684289371,698331530200), powerIntervalFromScaled (223220697162456617/1000000000000000000:ℚ) (1125519270542,1129027887597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316), powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225)⟩,⟨powerIntervalFromScaled (110890102858243383/1000000000000000000:ℚ) (406228857080,408087360452), powerIntervalFromScaled (22432576120734049/125000000000000000:ℚ) (819060109432,821985581158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (85573738064185177/1000000000000000000:ℚ) (278499712739,279924384691), powerIntervalFromScaled (18202626581975347/125000000000000000:ℚ) (604135797909,606556611393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15629261957271,15661163880615), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943)⟩,⟨powerIntervalFromScaled (157571028272785177/1000000000000000000:ℚ) (677683985129,680288141453), powerIntervalFromScaled (27689190427287847/125000000000000000:ℚ) (1113002775661,1116490165385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532)⟩,⟨powerIntervalFromScaled (14498724858099653/125000000000000000:ℚ) (433724767037,435668405227), powerIntervalFromScaled (185773012486114823/1000000000000000000:ℚ) (861360069149,864374603111)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717)⟩,⟨powerIntervalFromScaled (87579863872295899/1000000000000000000:ℚ) (288060585613,289520241329), powerIntervalFromScaled (18582683327180977/125000000000000000:ℚ) (622596709111,625064687338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638)⟩,⟨powerIntervalFromScaled (155074201780195899/1000000000000000000:ℚ) (662098970422,664665272328), powerIntervalFromScaled (27521497737230977/125000000000000000:ℚ) (1103197831812,1106668452633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943)⟩,⟨powerIntervalFromScaled (15091164974894023/125000000000000000:ℚ) (459779041990,461801048460), powerIntervalFromScaled (191726552550304101/1000000000000000000:ℚ) (901861645769,904958672885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (90050350016068419/1000000000000000000:ℚ) (299972526306,301475135131), powerIntervalFromScaled (152165429411158589/1000000000000000000:ℚ) (644086660297,646608558478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (152944255849268419/1000000000000000000:ℚ) (648894193540,651428012767), powerIntervalFromScaled (219198119024758589/1000000000000000000:ℚ) (1096097206857,1099555606242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943), powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110)⟩,⟨powerIntervalFromScaled (125106582103641411/1000000000000000000:ℚ) (484260804201,486354523023), powerIntervalFromScaled (197318967808231581/1000000000000000000:ℚ) (940433563290,943606736464)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330)⟩,⟨powerIntervalFromScaled (46493809317329471/500000000000000000:ℚ) (314330389324,315883874103), powerIntervalFromScaled (156135136942725799/1000000000000000000:ℚ) (668707361898,671289778198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155)⟩,⟨powerIntervalFromScaled (75591686426079471/500000000000000000:ℚ) (638040631282,640547464554), powerIntervalFromScaled (218593944331925799/1000000000000000000:ℚ) (1091699281787,1095150078663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119)⟩,⟨powerIntervalFromScaled (129119539672074201/1000000000000000000:ℚ) (507051683409,509210569477), powerIntervalFromScaled (101274018922120529/500000000000000000:ℚ) (976954139781,980197325678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (24098512738302207/250000000000000000:ℚ) (331242632998,332854844858), powerIntervalFromScaled (160572787600204049/1000000000000000000:ℚ) (696570492635,699219837306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (37448424072977207/250000000000000000:ℚ) (629515703670,632001156121), powerIntervalFromScaled (218361431807604049/1000000000000000000:ℚ) (1090008247875,1093456114806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962)⟩,⟨powerIntervalFromScaled (132766182490095951/1000000000000000000:ℚ) (528044819895,530262435723), powerIntervalFromScaled (51852895418322793/250000000000000000:ℚ) (1011310701841,1014617970998)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527)⟩,⟨powerIntervalFromScaled (25067997182299781/250000000000000000:ℚ) (350830439199,352509129246), powerIntervalFromScaled (5171266986358607/31250000000000000:ℚ) (727797201201,730519664438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704)⟩,⟨powerIntervalFromScaled (37194333052874781/250000000000000000:ℚ) (623303655907,625773424577), powerIntervalFromScaled (6828203786514857/31250000000000000:ℚ) (1091034274757,1094483919864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010)⟩,⟨powerIntervalFromScaled (4251391729660143/31250000000000000:ℚ) (547144069239,549414079040), powerIntervalFromScaled (52976864079775219/250000000000000000:ℚ) (1043399097617,1046764713151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (104623735620556179/1000000000000000000:ℚ) (373226773127,374979561157), powerIntervalFromScaled (170860532044009063/1000000000000000000:ℚ) (762517580917,765319099500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (148136350527656179/1000000000000000000:ℚ) (619395900590,621855757949), powerIntervalFromScaled (219019119065509063/1000000000000000000:ℚ) (1094793647659,1098249796267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459)⟩,⟨powerIntervalFromScaled (138952656629390937/1000000000000000000:ℚ) (564263367622,566579529209), powerIntervalFromScaled (216033555467743821/1000000000000000000:ℚ) (1073123291785,1076541696911)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013)⟩,⟨powerIntervalFromScaled (109451558484238327/1000000000000000000:ℚ) (398575419137,400409759536), powerIntervalFromScaled (176714846462597781/1000000000000000000:ℚ) (800870129843,803756352672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914)⟩,⟨powerIntervalFromScaled (147872786294138327/1000000000000000000:ℚ) (617791313769,620247091197), powerIntervalFromScaled (219913100228097781/1000000000000000000:ℚ) (1101308872559,1104776248531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784)⟩,⟨powerIntervalFromScaled (141488637142902219/1000000000000000000:ℚ) (579326227451,581682382355), powerIntervalFromScaled (219787808192861673/1000000000000000000:ℚ) (1100395029603,1103860834120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (114757688607350553/1000000000000000000:ℚ) (427030022975,428953168112), powerIntervalFromScaled (18304554756648451/100000000000000000:ℚ) (843001207401,845977460032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (147988640899650553/1000000000000000000:ℚ) (618496479306,620954050468), powerIntervalFromScaled (22118630854748451/100000000000000000:ℚ) (1110608748511,1114092055269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171)⟩,⟨powerIntervalFromScaled (14365059903881549/100000000000000000:ℚ) (592265340988,594655403115), powerIntervalFromScaled (223168177745549447/1000000000000000000:ℚ) (1125133559912,1128641525800)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116)⟩,⟨powerIntervalFromScaled (120544322876134057/1000000000000000000:ℚ) (458753164536,460772125997), powerIntervalFromScaled (189854664491421313/1000000000000000000:ℚ) (889064496922,892135745263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832)⟩,⟨powerIntervalFromScaled (148485883204534057/1000000000000000000:ℚ) (621525877184,623991141194), powerIntervalFromScaled (222840558108121313/1000000000000000000:ℚ) (1122728407070,1126232308253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943)⟩,⟨powerIntervalFromScaled (145436694761278687/1000000000000000000:ℚ) (603022275291,605440218372), powerIntervalFromScaled (226172660406565943/1000000000000000000:ℚ) (1147265409124,1150810435349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (63406812444384583/500000000000000000:ℚ) (493915478837,496036986865), powerIntervalFromScaled (197144195772941889/1000000000000000000:ℚ) (939220481872,942391295158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (74683225310484583/500000000000000000:ℚ) (626902012795,629380877087), powerIntervalFromScaled (224877634166841889/1000000000000000000:ℚ) (1137709319195,1141238418957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980)⟩,⟨powerIntervalFromScaled (146845106059058111/1000000000000000000:ℚ) (611547246127,613987090167), powerIntervalFromScaled (114399642197615417/500000000000000000:ℚ) (1166724199937,1170301306563)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683)⟩,⟨powerIntervalFromScaled (33391931503230897/250000000000000000:ℚ) (532694836991,534925298533), powerIntervalFromScaled (10245805515404509/50000000000000000:ℚ) (993635941757,996910454976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (37658062534980897/250000000000000000:ℚ) (634655485796,637153848603), powerIntervalFromScaled (11364964704234509/50000000000000000:ℚ) (1155599270674,1159158093586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129)⟩,⟨powerIntervalFromScaled (7393702152175491/50000000000000000:ℚ) (617798961800,620254758689), powerIntervalFromScaled (57761527207919103/250000000000000000:ℚ) (1183450509819,1187054821490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (140808726393265233/1000000000000000000:ℚ) (575275593953,577621049658), powerIntervalFromScaled (53293087067991729/250000000000000000:ℚ) (1052483472202,1055865348100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (152285159308665233/1000000000000000000:ℚ) (644824998751,647348731083), powerIntervalFromScaled (57526817053466729/250000000000000000:ℚ) (1176452307543,1180045278091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600)⟩,⟨powerIntervalFromScaled (37130435822783271/250000000000000000:ℚ) (621744530413,624210348853), powerIntervalFromScaled (232911222749234767/1000000000000000000:ℚ) (1197391765438,1201018494300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705)⟩,⟨powerIntervalFromScaled (148538695911624823/1000000000000000000:ℚ) (621847905684,624313986210), powerIntervalFromScaled (110957410996324739/500000000000000000:ℚ) (1115941032264,1119433423083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (154327027160424823/1000000000000000000:ℚ) (657457307324,660012234380), powerIntervalFromScaled (116651630371874739/500000000000000000:ℚ) (1200328653492,1203960075164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600), powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364)⟩,⟨powerIntervalFromScaled (74393235493975261/500000000000000000:ℚ) (623359426289,625829336157), powerIntervalFromScaled (234392744154275177/1000000000000000000:ℚ) (1208502170080,1212146598185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (115572708392562769/500000000000000000:ℚ) (1184191520820,1187797029892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (118444475253412769/500000000000000000:ℚ) (1227294601573,1230968635528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (74333258056987231/500000000000000000:ℚ) (622627513062,625095569328), powerIntervalFromScaled (47097763825731943/200000000000000000:ℚ) (1216742661840,1220400123091)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T26Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T26Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T26Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T26Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T26Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T26Pack4Fast.wy smallRowParametersB9T26Pack4Fast.wz smallRowParametersB9T26Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T27Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8157661273129/8000000000000:ℚ),(7856365273129/8000000000000:ℚ),(-618169/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574)⟩,⟨powerIntervalFromScaled (205155848718666113/250000000000000000:ℚ) (7497909472465,7500986627486), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704)⟩,⟨powerIntervalFromScaled (193050938640416113/250000000000000000:ℚ) (6862272192005,6865955089966), powerIntervalFromScaled (116463399811577571/125000000000000000:ℚ) (9020940180332,9022264709578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (179945998769341113/250000000000000000:ℚ) (6194378003986,6198606796319), powerIntervalFromScaled (112471391713690071/125000000000000000:ℚ) (8574085095967,8575964817677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574), powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079)⟩,⟨powerIntervalFromScaled (909508617036678621/1000000000000000000:ℚ) (8709578663484,8711293466068), powerIntervalFromScaled (98125461971653903/100000000000000000:ℚ) (9728123436838,9728505528647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384)⟩,⟨powerIntervalFromScaled (862570157206178621/1000000000000000000:ℚ) (8062631593953,8065105966325), powerIntervalFromScaled (93316364747593903/100000000000000000:ℚ) (9041488159816,9042786389542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (797983173271078621/1000000000000000000:ℚ) (7198500081058,7201872538394), powerIntervalFromScaled (88098612795823903/100000000000000000:ℚ) (8314589098341,8316776122840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (230205081439294511/250000000000000000:ℚ) (8867810474796,8869328887825), powerIntervalFromScaled (988674956460215623/1000000000000000000:ℚ) (9835464448386,9835696959643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (219468615110869511/250000000000000000:ℚ) (8271846502404,8274083047751), powerIntervalFromScaled (941996595884815623/1000000000000000000:ℚ) (9166419185894,9167556090584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (199932331044944511/250000000000000000:ℚ) (7221455934951,7224806369637), powerIntervalFromScaled (877646775866715623/1000000000000000000:ℚ) (8268721685935,8270961839331)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (458698554638473787/500000000000000000:ℚ) (8819831228587,8821409618888), powerIntervalFromScaled (981893523487073797/1000000000000000000:ℚ) (9737351146578,9737720445450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632)⟩,⟨powerIntervalFromScaled (440528401987273787/500000000000000000:ℚ) (8315560722504,8317746617654), powerIntervalFromScaled (939137833273173797/1000000000000000000:ℚ) (9125926753976,9127116214077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (393969688662423787/500000000000000000:ℚ) (7066904875717,7070401557415), powerIntervalFromScaled (861211871607173797/1000000000000000000:ℚ) (8044144704602,8046639723461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (112436174660173919/125000000000000000:ℚ) (8570174758349,8572059194605), powerIntervalFromScaled (120156307651007871/125000000000000000:ℚ) (9440595166091,9441369575083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386)⟩,⟨powerIntervalFromScaled (109057100546823919/125000000000000000:ℚ) (8197593328647,8199915154133), powerIntervalFromScaled (115629321111282871/125000000000000000:ℚ) (8926988550561,8928432478405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (95366407447536419/125000000000000000:ℚ) (6742574896442,6746362708509), powerIntervalFromScaled (104012994422795371/125000000000000000:ℚ) (7651190157270,7654109503367)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (451415847537362769/500000000000000000:ℚ) (8616599914155,8618428213789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224)⟩,⟨powerIntervalFromScaled (13602493773/19531250000:ℚ) (5904023592947,5908458331468), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412)⟩,⟨powerIntervalFromScaled (1837881166897/2500000000000:ℚ) (6387965200291,6392045856141), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176)⟩,⟨powerIntervalFromScaled (340778187989/625000000000:ℚ) (4133462884116,4138669621334), powerIntervalFromScaled (345589013298982093/500000000000000000:ℚ) (5839065034832,5843543099216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (69419055277267129/125000000000000000:ℚ) (4245544358852,4250730227600), powerIntervalFromScaled (376130341693026213/500000000000000000:ℚ) (6605650053818,6609554166820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (80612715829579629/125000000000000000:ℚ) (5278424189179,5283232146537), powerIntervalFromScaled (395492488974376213/500000000000000000:ℚ) (7106728316624,7110187770605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (50713436022442129/125000000000000000:ℚ) (2687292009878,2692328412015), powerIntervalFromScaled (300420420095426213/500000000000000000:ℚ) (4761418556296,4766455645144)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136)⟩,⟨powerIntervalFromScaled (418992527751484377/1000000000000000000:ℚ) (2816422005904,2821511721120), powerIntervalFromScaled (676778955964121379/1000000000000000000:ℚ) (5662722956115,5667313414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240)⟩,⟨powerIntervalFromScaled (571932128241084377/1000000000000000000:ℚ) (4431419787759,4436561808011), powerIntervalFromScaled (766483301368321379/1000000000000000000:ℚ) (6788349649526,6792097694582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858)⟩,⟨powerIntervalFromScaled (277218177079284377/1000000000000000000:ℚ) (1543129557234,1547244121297), powerIntervalFromScaled (526738378017021379/1000000000000000000:ℚ) (3930695250742,3935928655331)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136), powerIntervalFromScaled (159992501/171316480:ℚ) (8603220752238,8609106133752)⟩,⟨powerIntervalFromScaled (49639203118759929/125000000000000000:ℚ) (2604778841666,2609776570648), powerIntervalFromScaled (110199101486121381/200000000000000000:ℚ) (4197114565200,4202309974924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841)⟩,⟨powerIntervalFromScaled (73320874267647429/125000000000000000:ℚ) (4597551275124,4602644688608), powerIntervalFromScaled (140873495484301381/200000000000000000:ℚ) (6002072768547,6006440186681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9962874934818,9963043372909)⟩,⟨powerIntervalFromScaled (32714987629297429/125000000000000000:ℚ) (1419086204694,1423039932386), powerIntervalFromScaled (81738669564981381/200000000000000000:ℚ) (2716148662489,2721197731274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8603220752238,8609106133752), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (86089554487037313/250000000000000000:ℚ) (2116409484042,2121097621611), powerIntervalFromScaled (128625700311033887/250000000000000000:ℚ) (3798405492143,3803648307195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (143398421836087313/250000000000000000:ℚ) (4450184787967,4455321756351), powerIntervalFromScaled (176146932815408887/250000000000000000:ℚ) (6004806796943,6009172305039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9962874934818,9963043372909), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (54141524077962313/250000000000000000:ℚ) (1076978715759,1080403881238), powerIntervalFromScaled (94634345746533887/250000000000000000:ℚ) (2429206197672,2434109082231)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577)⟩,⟨powerIntervalFromScaled (294443567223003791/1000000000000000000:ℚ) (1684756973602,1689037825041), powerIntervalFromScaled (481414342239505197/1000000000000000000:ℚ) (3447867300923,3453102662212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700)⟩,⟨powerIntervalFromScaled (567140098610703791/1000000000000000000:ℚ) (4377439944326,4382595864066), powerIntervalFromScaled (711524606070305197/1000000000000000000:ℚ) (6091114142841,6095418448218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282)⟩,⟨powerIntervalFromScaled (176235452752503791/1000000000000000000:ℚ) (797707424324,800586763083), powerIntervalFromScaled (353917957109305197/1000000000000000000:ℚ) (2202531101960,2207284558091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (61925974371264683/250000000000000000:ℚ) (1309754335182,1313553504099), powerIntervalFromScaled (226129462867270487/500000000000000000:ℚ) (3147963437919,3153152247390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489)⟩,⟨powerIntervalFromScaled (141861906747764683/250000000000000000:ℚ) (4380897867725,4386052925373), powerIntervalFromScaled (362688818872670487/500000000000000000:ℚ) (6264621415741,6268797438374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (35242766938589683/250000000000000000:ℚ) (576241948307,578589960197), powerIntervalFromScaled (167328449123970487/500000000000000000:ℚ) (2030121619354,2034739298767)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152)⟩,⟨powerIntervalFromScaled (102233543895302573/500000000000000000:ℚ) (990466020563,993734611854), powerIntervalFromScaled (427046785938017303/1000000000000000000:ℚ) (2895628149007,2900746363836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336)⟩,⟨powerIntervalFromScaled (287366425486102573/500000000000000000:ℚ) (4463064411400,4468197847101), powerIntervalFromScaled (746327539247917303/1000000000000000000:ℚ) (6529897931988,6533864656267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497)⟩,⟨powerIntervalFromScaled (55487420828052573/500000000000000000:ℚ) (406681111276,408541035989), powerIntervalFromScaled (320907200474817303/1000000000000000000:ℚ) (1909773909239,1914284531284)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13878177967378,13898962150448)⟩,⟨powerIntervalFromScaled (232320405476030427/1000000000000000000:ℚ) (1192970018385,1196589662403), powerIntervalFromScaled (1761546829865481/5000000000000000:ℚ) (2187964427305,2192707178066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571)⟩,⟨powerIntervalFromScaled (629162306763730427/1000000000000000000:ℚ) (5091825552607,5096724917158), powerIntervalFromScaled (3605456699998981/5000000000000000:ℚ) (6210773035971,6214989612686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593)⟩,⟨powerIntervalFromScaled (146118029161530427/1000000000000000000:ℚ) (607141638769,609570185992), powerIntervalFromScaled (1296876879279481/5000000000000000:ℚ) (1400607015777,1404535490519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13878177967378,13898962150448), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (215696823353034571/1000000000000000000:ℚ) (1070687697810,1074101822020), powerIntervalFromScaled (85114098525259229/250000000000000000:ℚ) (2081569639268,2086229944119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023)⟩,⟨powerIntervalFromScaled (639844582073434571/1000000000000000000:ℚ) (5218239871646,5223078353600), powerIntervalFromScaled (183812870410684229/250000000000000000:ℚ) (6389218472842,6393298142174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (137234613287434571/1000000000000000000:ℚ) (554129733436,556418666930), powerIntervalFromScaled (63696499998859229/250000000000000000:ℚ) (1364654930478,1368533273441)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15235681789833,15265002483433)⟩,⟨powerIntervalFromScaled (25006081539165951/125000000000000000:ℚ) (959443664176,962653528960), powerIntervalFromScaled (41200882534350347/125000000000000000:ℚ) (1985654050923,1990233391805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491)⟩,⟨powerIntervalFromScaled (81543365875940951/125000000000000000:ℚ) (5367421017223,5372182048817), powerIntervalFromScaled (93926941122950347/125000000000000000:ℚ) (6594842724399,6598755845936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943)⟩,⟨powerIntervalFromScaled (16222469732790951/125000000000000000:ℚ) (510832630042,513002183806), powerIntervalFromScaled (31455557391912847/125000000000000000:ℚ) (1340214462723,1344057956188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15235681789833,15265002483433), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (185391784475995899/1000000000000000000:ℚ) (858786535312,861795736969), powerIntervalFromScaled (319775500968558589/1000000000000000000:ℚ) (1899971560461,1904472995200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096)⟩,⟨powerIntervalFromScaled (666721130834395899/1000000000000000000:ℚ) (5540557323007,5545221073987), powerIntervalFromScaled (769491146123758589/1000000000000000000:ℚ) (6827187227894,6830901187932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (123772147090495899/1000000000000000000:ℚ) (476755259860,478827185587), powerIntervalFromScaled (249967562066558589/1000000000000000000:ℚ) (1327225398626,1331050112978)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496)⟩,⟨powerIntervalFromScaled (85870735259029471/500000000000000000:ℚ) (768250960607,771065313590), powerIntervalFromScaled (310975297639204049/1000000000000000000:ℚ) (1824290008119,1828718052971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609)⟩,⟨powerIntervalFromScaled (341493328853379471/500000000000000000:ℚ) (5738539312303,5743082392393), powerIntervalFromScaled (789464323683004049/1000000000000000000:ℚ) (7086835888378,7090313978004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (59614882768329471/500000000000000000:ℚ) (451484182035,453481473351), powerIntervalFromScaled (249771504866704049/1000000000000000000:ℚ) (1325709351834,1329531862554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (39778092348474781/250000000000000000:ℚ) (687361488019,689988891605), powerIntervalFromScaled (303219518562709063/1000000000000000000:ℚ) (1758395585780,1762756090134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609), powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101)⟩,⟨powerIntervalFromScaled (175290576017949781/250000000000000000:ℚ) (5962330902794,5966725884615), powerIntervalFromScaled (811352068750109063/1000000000000000000:ℚ) (7374837053519,7378037692438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (29042487582849781/250000000000000000:ℚ) (434706362923,436652993373), powerIntervalFromScaled (251071915266109063/1000000000000000000:ℚ) (1335775142054,1339612237606)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387)⟩,⟨powerIntervalFromScaled (147518592546838327/1000000000000000000:ℚ) (615637027902,618087318334), powerIntervalFromScaled (29652075616678451/100000000000000000:ℚ) (1702097241554,1706397255501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575)⟩,⟨powerIntervalFromScaled (721266245828038327/1000000000000000000:ℚ) (6212967509151,6217182446127), powerIntervalFromScaled (83517084063568451/100000000000000000:ℚ) (7692301395695,7695177668978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (114609437713638327/1000000000000000000:ℚ) (426226695975,428147372041), powerIntervalFromScaled (25388389234948451/100000000000000000:ℚ) (1357622575531,1361490955607)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18543536542124,18595899398244)⟩,⟨powerIntervalFromScaled (176203607863334057/1000000000000000000:ℚ) (797497472937,800376354074), powerIntervalFromScaled (255509676362121313/1000000000000000000:ℚ) (1370304555716,1374190865153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168)⟩,⟨powerIntervalFromScaled (766136235470934057/1000000000000000000:ℚ) (6783872773037,6787624726834), powerIntervalFromScaled (825555103007321313/1000000000000000000:ℚ) (7563635149008,7566645177660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832)⟩,⟨powerIntervalFromScaled (148485883204534057/1000000000000000000:ℚ) (621525877184,623991141194), powerIntervalFromScaled (222840558108121313/1000000000000000000:ℚ) (1122728407070,1126232308253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18543536542124,18595899398244), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (85887894655934583/500000000000000000:ℚ) (768474588685,771289441028), powerIntervalFromScaled (252390748146541889/1000000000000000000:ℚ) (1346007873753,1349859685085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007)⟩,⟨powerIntervalFromScaled (389059063251034583/500000000000000000:ℚ) (6938963995213,6942578107531), powerIntervalFromScaled (838464192390641889/1000000000000000000:ℚ) (7736525210107,7739354800369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (74683225310484583/500000000000000000:ℚ) (626902012795,629380877087), powerIntervalFromScaled (224877634166841889/1000000000000000000:ℚ) (1137709319195,1141238418957)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504)⟩,⟨powerIntervalFromScaled (41903983257705897/250000000000000000:ℚ) (741517442800,744271422443), powerIntervalFromScaled (12477062655154509/50000000000000000:ℚ) (1323929583264,1327749503864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007), powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970)⟩,⟨powerIntervalFromScaled (197648300946055897/250000000000000000:ℚ) (7101601654207,7105065918544), powerIntervalFromScaled (42593178054519509/50000000000000000:ℚ) (7917271532500,7919906606599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (37658062534980897/250000000000000000:ℚ) (634655485796,637153848603), powerIntervalFromScaled (11364964704234509/50000000000000000:ℚ) (1155599270674,1159158093586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (163725605477465233/1000000000000000000:ℚ) (716581744491,719278170896), powerIntervalFromScaled (61740656972766729/250000000000000000:ℚ) (1304048978875,1307839733846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842)⟩,⟨powerIntervalFromScaled (803563518426565233/1000000000000000000:ℚ) (7271942652205,7275244287568), powerIntervalFromScaled (216438775548666729/250000000000000000:ℚ) (8106032281316,8108457946194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (152285159308665233/1000000000000000000:ℚ) (644824998751,647348731083), powerIntervalFromScaled (57526817053466729/250000000000000000:ℚ) (1176452307543,1180045278091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954)⟩,⟨powerIntervalFromScaled (160106347486724823/1000000000000000000:ℚ) (693625072089,696267418118), powerIntervalFromScaled (122328142899574739/500000000000000000:ℚ) (1286347709432,1290112132147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649)⟩,⟨powerIntervalFromScaled (817031091917224823/1000000000000000000:ℚ) (7450147614690,7453273035315), powerIntervalFromScaled (440070340784574739/500000000000000000:ℚ) (8302969016622,8305169534971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (154327027160424823/1000000000000000000:ℚ) (657457307324,660012234380), powerIntervalFromScaled (116651630371874739/500000000000000000:ℚ) (1200328653492,1203960075164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (121311808748162769/500000000000000000:ℚ) (1270809919101,1274550941611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (447511069339162769/500000000000000000:ℚ) (8508246605606,8510205366991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (118444475253412769/500000000000000000:ℚ) (1227294601573,1230968635528)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T27Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T27Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (843204942349696209/1000000000000000000:ℚ) (7800324336896,7803085946820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (140977144471291113/250000000000000000:ℚ) (4341155754422,4346320484916), powerIntervalFromScaled (95138467036052571/125000000000000000:ℚ) (6719113109206,6722921132493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704)⟩,⟨powerIntervalFromScaled (193050938640416113/250000000000000000:ℚ) (6862272192005,6865955089966), powerIntervalFromScaled (116463399811577571/125000000000000000:ℚ) (9020940180332,9022264709578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (179945998769341113/250000000000000000:ℚ) (6194378003986,6198606796319), powerIntervalFromScaled (112471391713690071/125000000000000000:ℚ) (8574085095967,8575964817677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (635372700734678621/1000000000000000000:ℚ) (5165201283087,5170065846299), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384)⟩,⟨powerIntervalFromScaled (862570157206178621/1000000000000000000:ℚ) (8062631593953,8065105966325), powerIntervalFromScaled (93316364747593903/100000000000000000:ℚ) (9041488159816,9042786389542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (797983173271078621/1000000000000000000:ℚ) (7198500081058,7201872538394), powerIntervalFromScaled (88098612795823903/100000000000000000:ℚ) (8314589098341,8316776122840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (157878900694844511/250000000000000000:ℚ) (5119590983067,5124477354712), powerIntervalFromScaled (715252848404715623/1000000000000000000:ℚ) (6137659488587,6141930063131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (219468615110869511/250000000000000000:ℚ) (8271846502404,8274083047751), powerIntervalFromScaled (941996595884815623/1000000000000000000:ℚ) (9166419185894,9167556090584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (199932331044944511/250000000000000000:ℚ) (7221455934951,7224806369637), powerIntervalFromScaled (877646775866715623/1000000000000000000:ℚ) (8268721685935,8270961839331)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (307645888096723787/500000000000000000:ℚ) (4929139567254,4934110688886), powerIntervalFromScaled (693106726995173797/1000000000000000000:ℚ) (5862813808280,5867276151512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632)⟩,⟨powerIntervalFromScaled (440528401987273787/500000000000000000:ℚ) (8315560722504,8317746617654), powerIntervalFromScaled (939137833273173797/1000000000000000000:ℚ) (9125926753976,9127116214077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (393969688662423787/500000000000000000:ℚ) (7066904875717,7070401557415), powerIntervalFromScaled (861211871607173797/1000000000000000000:ℚ) (8044144704602,8046639723461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (73381687981786419/125000000000000000:ℚ) (4603106853302,4608198491819), powerIntervalFromScaled (82432088959082871/125000000000000000:ℚ) (5452842528984,5457556542871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386)⟩,⟨powerIntervalFromScaled (109057100546823919/125000000000000000:ℚ) (8197593328647,8199915154133), powerIntervalFromScaled (115629321111282871/125000000000000000:ℚ) (8926988550561,8928432478405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (95366407447536419/125000000000000000:ℚ) (6742574896442,6746362708509), powerIntervalFromScaled (104012994422795371/125000000000000000:ℚ) (7651190157270,7654109503367)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (308730477243862769/500000000000000000:ℚ) (4954472240525,4959432684914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (451415847537362769/500000000000000000:ℚ) (8616599914155,8618428213789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840)⟩,⟨powerIntervalFromScaled (46135504177/125000000000:ℚ) (2341345788448,2346194496122), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412)⟩,⟨powerIntervalFromScaled (1837881166897/2500000000000:ℚ) (6387965200291,6392045856141), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176)⟩,⟨powerIntervalFromScaled (340778187989/625000000000:ℚ) (4133462884116,4138669621334), powerIntervalFromScaled (345589013298982093/500000000000000000:ℚ) (5839065034832,5843543099216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (29669163308779629/125000000000000000:ℚ) (1230800472052,1234479983559), powerIntervalFromScaled (212100193982876213/500000000000000000:ℚ) (2867557831470,2872666303886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (80612715829579629/125000000000000000:ℚ) (5278424189179,5283232146537), powerIntervalFromScaled (395492488974376213/500000000000000000:ℚ) (7106728316624,7110187770605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5810091214714,5824448992176), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (50713436022442129/125000000000000000:ℚ) (2687292009878,2692328412015), powerIntervalFromScaled (300420420095426213/500000000000000000:ℚ) (4761418556296,4766455645144)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (121936461063184377/1000000000000000000:ℚ) (466490696336,468532543962), powerIntervalFromScaled (357772088108821379/1000000000000000000:ℚ) (2237555349428,2242333985137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240)⟩,⟨powerIntervalFromScaled (571932128241084377/1000000000000000000:ℚ) (4431419787759,4436561808011), powerIntervalFromScaled (766483301368321379/1000000000000000000:ℚ) (6788349649526,6792097694582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858)⟩,⟨powerIntervalFromScaled (277218177079284377/1000000000000000000:ℚ) (1543129557234,1547244121297), powerIntervalFromScaled (526738378017021379/1000000000000000000:ℚ) (3930695250742,3935928655331)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841)⟩,⟨powerIntervalFromScaled (73320874267647429/125000000000000000:ℚ) (4597551275124,4602644688608), powerIntervalFromScaled (140873495484301381/200000000000000000:ℚ) (6002072768547,6006440186681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9034691697809,9038861483858), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9962874934818,9963043372909)⟩,⟨powerIntervalFromScaled (32714987629297429/125000000000000000:ℚ) (1419086204694,1423039932386), powerIntervalFromScaled (81738669564981381/200000000000000000:ℚ) (2716148662489,2721197731274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (19974517555737313/250000000000000000:ℚ) (252006247866,253331473380), powerIntervalFromScaled (58079722204708887/250000000000000000:ℚ) (1192958674142,1196578299953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (143398421836087313/250000000000000000:ℚ) (4450184787967,4455321756351), powerIntervalFromScaled (176146932815408887/250000000000000000:ℚ) (6004806796943,6009172305039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9962874934818,9963043372909), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (54141524077962313/250000000000000000:ℚ) (1076978715759,1080403881238), powerIntervalFromScaled (94634345746533887/250000000000000000:ℚ) (2429206197672,2434109082231)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (51292731546603791/1000000000000000000:ℚ) (132141801657,132958947156), powerIntervalFromScaled (217963826049905197/1000000000000000000:ℚ) (1087118416905,1090561268142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700)⟩,⟨powerIntervalFromScaled (567140098610703791/1000000000000000000:ℚ) (4377439944326,4382595864066), powerIntervalFromScaled (711524606070305197/1000000000000000000:ℚ) (6091114142841,6095418448218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282)⟩,⟨powerIntervalFromScaled (176235452752503791/1000000000000000000:ℚ) (797707424324,800586763083), powerIntervalFromScaled (353917957109305197/1000000000000000000:ℚ) (2202531101960,2207284558091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (7312838437639683/250000000000000000:ℚ) (58311740155,58740764264), powerIntervalFromScaled (105206082001070487/500000000000000000:ℚ) (1032691901405,1036038206810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489)⟩,⟨powerIntervalFromScaled (141861906747764683/250000000000000000:ℚ) (4380897867725,4386052925373), powerIntervalFromScaled (362688818872670487/500000000000000000:ℚ) (6264621415741,6268797438374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11959049929424,11968823384282), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (35242766938589683/250000000000000000:ℚ) (576241948307,578589960197), powerIntervalFromScaled (167328449123970487/500000000000000000:ℚ) (2030121619354,2034739298767)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (31775416254402573/500000000000000000:ℚ) (180551567949,181587289469), powerIntervalFromScaled (80885270106388719/500000000000000000:ℚ) (704151812355,706819089430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734)⟩,⟨powerIntervalFromScaled (306497319316202573/500000000000000000:ℚ) (4902356951865,4907339160180), powerIntervalFromScaled (349123683756338719/500000000000000000:ℚ) (5926259712626,5930679385787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13586779397516,13605808750453)⟩,⟨powerIntervalFromScaled (84045973230252573/500000000000000000:ℚ) (744586840748,747347821157), powerIntervalFromScaled (136413514369788719/500000000000000000:ℚ) (1507654152231,1511724223185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (5942893989241673/100000000000000000:ℚ) (163749397529,164711658176), powerIntervalFromScaled (161492434551217303/1000000000000000000:ℚ) (702389216607,705052334991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336)⟩,⟨powerIntervalFromScaled (62016857212761673/100000000000000000:ℚ) (4986150115406,4991096948691), powerIntervalFromScaled (708763119557017303/1000000000000000000:ℚ) (6056709976209,6061038888555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13586779397516,13605808750453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497)⟩,⟨powerIntervalFromScaled (15641056281151673/100000000000000000:ℚ) (670426305275,673012897849), powerIntervalFromScaled (265395115420017303/1000000000000000000:ℚ) (1448205972860,1452198799393)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (57078858480630427/1000000000000000000:ℚ) (154403013341,155323357430), powerIntervalFromScaled (815011373203981/5000000000000000:ℚ) (711975000759,714660660131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571)⟩,⟨powerIntervalFromScaled (629162306763730427/1000000000000000000:ℚ) (5091825552607,5096724917158), powerIntervalFromScaled (3605456699998981/5000000000000000:ℚ) (6210773035971,6214989612686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593)⟩,⟨powerIntervalFromScaled (146118029161530427/1000000000000000000:ℚ) (607141638769,609570185992), powerIntervalFromScaled (1296876879279481/5000000000000000:ℚ) (1400607015777,1404535490519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (56522888285034571/1000000000000000000:ℚ) (152217215545,153127641708), powerIntervalFromScaled (41580047451409229/250000000000000000:ℚ) (733182486465,735917363758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023)⟩,⟨powerIntervalFromScaled (639844582073434571/1000000000000000000:ℚ) (5218239871646,5223078353600), powerIntervalFromScaled (183812870410684229/250000000000000000:ℚ) (6389218472842,6393298142174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (137234613287434571/1000000000000000000:ℚ) (554129733436,556418666930), powerIntervalFromScaled (63696499998859229/250000000000000000:ℚ) (1364654930478,1368533273441)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (7222808456715951/125000000000000000:ℚ) (157183215629,158116110805), powerIntervalFromScaled (21433194336725347/125000000000000000:ℚ) (766453779942,769264116461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491)⟩,⟨powerIntervalFromScaled (81543365875940951/125000000000000000:ℚ) (5367421017223,5372182048817), powerIntervalFromScaled (93926941122950347/125000000000000000:ℚ) (6594842724399,6598755845936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943)⟩,⟨powerIntervalFromScaled (16222469732790951/125000000000000000:ℚ) (510832630042,513002183806), powerIntervalFromScaled (31455557391912847/125000000000000000:ℚ) (1340214462723,1344057956188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (60878241257295899/1000000000000000000:ℚ) (169598481392,170586582587), powerIntervalFromScaled (178457046786158589/1000000000000000000:ℚ) (812396920999,815308083063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096)⟩,⟨powerIntervalFromScaled (666721130834395899/1000000000000000000:ℚ) (5540557323007,5545221073987), powerIntervalFromScaled (769491146123758589/1000000000000000000:ℚ) (6827187227894,6830901187932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (123772147090495899/1000000000000000000:ℚ) (476755259860,478827185587), powerIntervalFromScaled (249967562066558589/1000000000000000000:ℚ) (1327225398626,1331050112978)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330)⟩,⟨powerIntervalFromScaled (46493809317329471/500000000000000000:ℚ) (314330389324,315883874103), powerIntervalFromScaled (156135136942725799/1000000000000000000:ℚ) (668707361898,671289778198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11367109903640,11373762854619)⟩,⟨powerIntervalFromScaled (352241478702879471/500000000000000000:ℚ) (6003506182082,6007872599030), powerIntervalFromScaled (758286763148225799/1000000000000000000:ℚ) (6682868499515,6686707516410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155)⟩,⟨powerIntervalFromScaled (75591686426079471/500000000000000000:ℚ) (638040631282,640547464554), powerIntervalFromScaled (218593944331925799/1000000000000000000:ℚ) (1091699281787,1095150078663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (24098512738302207/250000000000000000:ℚ) (331242632998,332854844858), powerIntervalFromScaled (160572787600204049/1000000000000000000:ℚ) (696570492635,699219837306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11367109903640,11373762854619), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609)⟩,⟨powerIntervalFromScaled (178387647115502207/250000000000000000:ℚ) (6116393797761,6120679845874), powerIntervalFromScaled (768295570013504049/1000000000000000000:ℚ) (6811741518694,6815469072118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (37448424072977207/250000000000000000:ℚ) (629515703670,632001156121), powerIntervalFromScaled (218361431807604049/1000000000000000000:ℚ) (1090008247875,1093456114806)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527)⟩,⟨powerIntervalFromScaled (25067997182299781/250000000000000000:ℚ) (350830439199,352509129246), powerIntervalFromScaled (5171266986358607/31250000000000000:ℚ) (727797201201,730519664438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11796980654867,11805886076906)⟩,⟨powerIntervalFromScaled (180774605147824781/250000000000000000:ℚ) (6235969669327,6240167352453), powerIntervalFromScaled (24336958582889857/31250000000000000:ℚ) (6947597890637,6951204183308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704)⟩,⟨powerIntervalFromScaled (37194333052874781/250000000000000000:ℚ) (623303655907,625773424577), powerIntervalFromScaled (6828203786514857/31250000000000000:ℚ) (1091034274757,1094483919864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (104623735620556179/1000000000000000000:ℚ) (373226773127,374979561157), powerIntervalFromScaled (170860532044009063/1000000000000000000:ℚ) (762517580917,765319099500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11796980654867,11805886076906), powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101)⟩,⟨powerIntervalFromScaled (733128704268056179/1000000000000000000:ℚ) (6362366491772,6366467221035), powerIntervalFromScaled (789750153150909063/1000000000000000000:ℚ) (7090573630471,7094048224559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (148136350527656179/1000000000000000000:ℚ) (619395900590,621855757949), powerIntervalFromScaled (219019119065509063/1000000000000000000:ℚ) (1094793647659,1098249796267)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013)⟩,⟨powerIntervalFromScaled (109451558484238327/1000000000000000000:ℚ) (398575419137,400409759536), powerIntervalFromScaled (176714846462597781/1000000000000000000:ℚ) (800870129843,803756352672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916)⟩,⟨powerIntervalFromScaled (743643653893938327/1000000000000000000:ℚ) (6495721202170,6499715765770), powerIntervalFromScaled (801200048514297781/1000000000000000000:ℚ) (7240808647198,7244140435184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914)⟩,⟨powerIntervalFromScaled (147872786294138327/1000000000000000000:ℚ) (617791313769,620247091197), powerIntervalFromScaled (219913100228097781/1000000000000000000:ℚ) (1101308872559,1104776248531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (114757688607350553/1000000000000000000:ℚ) (427030022975,428953168112), powerIntervalFromScaled (18304554756648451/100000000000000000:ℚ) (843001207401,845977460032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575)⟩,⟨powerIntervalFromScaled (754645449014050553/1000000000000000000:ℚ) (6636174901632,6640053434578), powerIntervalFromScaled (81313437176828451/100000000000000000:ℚ) (7398446666234,7401623841745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (147988640899650553/1000000000000000000:ℚ) (618496479306,620954050468), powerIntervalFromScaled (22118630854748451/100000000000000000:ℚ) (1110608748511,1114092055269)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116)⟩,⟨powerIntervalFromScaled (120544322876134057/1000000000000000000:ℚ) (458753164536,460772125997), powerIntervalFromScaled (189854664491421313/1000000000000000000:ℚ) (889064496922,892135745263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168)⟩,⟨powerIntervalFromScaled (766136235470934057/1000000000000000000:ℚ) (6783872773037,6787624726834), powerIntervalFromScaled (825555103007321313/1000000000000000000:ℚ) (7563635149008,7566645177660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832)⟩,⟨powerIntervalFromScaled (148485883204534057/1000000000000000000:ℚ) (621525877184,623991141194), powerIntervalFromScaled (222840558108121313/1000000000000000000:ℚ) (1122728407070,1126232308253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (63406812444384583/500000000000000000:ℚ) (493915478837,496036986865), powerIntervalFromScaled (197144195772941889/1000000000000000000:ℚ) (939220481872,942391295158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007)⟩,⟨powerIntervalFromScaled (389059063251034583/500000000000000000:ℚ) (6938963995213,6942578107531), powerIntervalFromScaled (838464192390641889/1000000000000000000:ℚ) (7736525210107,7739354800369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (74683225310484583/500000000000000000:ℚ) (626902012795,629380877087), powerIntervalFromScaled (224877634166841889/1000000000000000000:ℚ) (1137709319195,1141238418957)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683)⟩,⟨powerIntervalFromScaled (33391931503230897/250000000000000000:ℚ) (532694836991,534925298533), powerIntervalFromScaled (10245805515404509/50000000000000000:ℚ) (993635941757,996910454976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007), powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970)⟩,⟨powerIntervalFromScaled (197648300946055897/250000000000000000:ℚ) (7101601654207,7105065918544), powerIntervalFromScaled (42593178054519509/50000000000000000:ℚ) (7917271532500,7919906606599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (37658062534980897/250000000000000000:ℚ) (634655485796,637153848603), powerIntervalFromScaled (11364964704234509/50000000000000000:ℚ) (1155599270674,1159158093586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (140808726393265233/1000000000000000000:ℚ) (575275593953,577621049658), powerIntervalFromScaled (53293087067991729/250000000000000000:ℚ) (1052483472202,1055865348100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842)⟩,⟨powerIntervalFromScaled (803563518426565233/1000000000000000000:ℚ) (7271942652205,7275244287568), powerIntervalFromScaled (216438775548666729/250000000000000000:ℚ) (8106032281316,8108457946194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (152285159308665233/1000000000000000000:ℚ) (644824998751,647348731083), powerIntervalFromScaled (57526817053466729/250000000000000000:ℚ) (1176452307543,1180045278091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705)⟩,⟨powerIntervalFromScaled (148538695911624823/1000000000000000000:ℚ) (621847905684,624313986210), powerIntervalFromScaled (110957410996324739/500000000000000000:ℚ) (1115941032264,1119433423083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649)⟩,⟨powerIntervalFromScaled (817031091917224823/1000000000000000000:ℚ) (7450147614690,7453273035315), powerIntervalFromScaled (440070340784574739/500000000000000000:ℚ) (8302969016622,8305169534971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (154327027160424823/1000000000000000000:ℚ) (657457307324,660012234380), powerIntervalFromScaled (116651630371874739/500000000000000000:ℚ) (1200328653492,1203960075164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (115572708392562769/500000000000000000:ℚ) (1184191520820,1187797029892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (447511069339162769/500000000000000000:ℚ) (8508246605606,8510205366991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (118444475253412769/500000000000000000:ℚ) (1227294601573,1230968635528)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T27Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T27Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T27Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T27Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T27Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T27Pack4Fast.wy smallRowParametersB9T27Pack4Fast.wz smallRowParametersB9T27Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T28Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7093356273129/8000000000000:ℚ),(5727244273129/8000000000000:ℚ),(-98639/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182)⟩,⟨powerIntervalFromScaled (203463867403466113/250000000000000000:ℚ) (7408005543872,7411173189179), powerIntervalFromScaled (226067813573712687/250000000000000000:ℚ) (8636619876707,8638423858526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (51477517/151161600:ℚ) (934947970472,945073709884)⟩,⟨powerIntervalFromScaled (196511938135916113/250000000000000000:ℚ) (7042205851645,7045725462065), powerIntervalFromScaled (219771906980037687/250000000000000000:ℚ) (8288502641852,8290719926969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (168803296821538619/200000000000000000:ℚ) (7811262196907,7814012077382), powerIntervalFromScaled (116434457101090071/125000000000000000:ℚ) (9017674877502,9019003579906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (934947970472,945073709884), powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356)⟩,⟨powerIntervalFromScaled (163048251931718619/200000000000000000:ℚ) (7426386443639,7429535713862), powerIntervalFromScaled (112982620578440071/125000000000000000:ℚ) (8630912490865,8632723412059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (143727967134938619/200000000000000000:ℚ) (6180040586458,6184280010684), powerIntervalFromScaled (102556439768265071/125000000000000000:ℚ) (7495622087949,7498701564376)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939)⟩,⟨powerIntervalFromScaled (849279118750678621/1000000000000000000:ℚ) (7882307797187,7884980961062), powerIntervalFromScaled (893281953639162577/1000000000000000000:ℚ) (8484161120664,8486148616030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (746168333093678621/1000000000000000000:ℚ) (6527869024744,6531837408832), powerIntervalFromScaled (797011107758162577/1000000000000000000:ℚ) (7185730708571,7189115371092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397)⟩,⟨powerIntervalFromScaled (85188905292821873/100000000000000000:ℚ) (7917616641417,7920251338454), powerIntervalFromScaled (89490952844763903/100000000000000000:ℚ) (8506687346706,8508647971227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (74220226180721873/100000000000000000:ℚ) (6477389664164,6481399054674), powerIntervalFromScaled (79209561941323903/100000000000000000:ℚ) (7121268205785,7124713988336)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445)⟩,⟨powerIntervalFromScaled (222389851365419511/250000000000000000:ℚ) (8432710154847,8434758704887), powerIntervalFromScaled (912174847227279907/1000000000000000000:ℚ) (8746794257652,8748463235292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314)⟩,⟨powerIntervalFromScaled (215433855593694511/250000000000000000:ℚ) (8051268894754,8053755964345), powerIntervalFromScaled (884075019612879907/1000000000000000000:ℚ) (8357087075320,8359224552333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (187184128488444511/250000000000000000:ℚ) (6560621770635,6564563250794), powerIntervalFromScaled (774647517588679907/1000000000000000000:ℚ) (6893928129917,6897582782459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (443722154821254619/500000000000000000:ℚ) (8403520234544,8405603224557), powerIntervalFromScaled (227482148062565939/250000000000000000:ℚ) (8715437431944,8717145035394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314), powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067)⟩,⟨powerIntervalFromScaled (430055655389054619/500000000000000000:ℚ) (8029175327558,8031687020182), powerIntervalFromScaled (220551923391940939/250000000000000000:ℚ) (8331387676212,8333555152468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (54491936779893051/62500000000000000:ℚ) (8189576851379,8191907826729), powerIntervalFromScaled (914277228182215623/1000000000000000000:ℚ) (8776174621868,8777807263151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630)⟩,⟨powerIntervalFromScaled (52864353497424301/62500000000000000:ℚ) (7835717254932,7838440831685), powerIntervalFromScaled (887037207734515623/1000000000000000000:ℚ) (8397905562996,8399995160994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (45175110704743051/62500000000000000:ℚ) (6232243558078,6236444044361), powerIntervalFromScaled (770928482798815623/1000000000000000000:ℚ) (6845770764587,6849468303790)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (430774157067423787/500000000000000000:ℚ) (8048722601983,8051212513792), powerIntervalFromScaled (225893260366260907/250000000000000000:ℚ) (8626908005910,8628723792786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078)⟩,⟨powerIntervalFromScaled (418609200564973787/500000000000000000:ℚ) (7719787120630,7722634422190), powerIntervalFromScaled (219401294780760907/250000000000000000:ℚ) (8268150838814,8270391651153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (353715134534823787/500000000000000000:ℚ) (6040126441474,6044467115604), powerIntervalFromScaled (188687561239285907/250000000000000000:ℚ) (6637517294616,6641394698031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (105890446887004791/125000000000000000:ℚ) (7853183565034,7855888288600), powerIntervalFromScaled (888838876464573797/1000000000000000000:ℚ) (8422762747184,8424823049935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441)⟩,⟨powerIntervalFromScaled (103116570608254791/125000000000000000:ℚ) (7555328569030,7558347126314), powerIntervalFromScaled (864564250532673797/1000000000000000000:ℚ) (8089796205815,8092240130845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (86040910322417291/125000000000000000:ℚ) (5804018206388,5808519219559), powerIntervalFromScaled (734900541837073797/1000000000000000000:ℚ) (6384776829357,6388859993366)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441), powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810)⟩,⟨powerIntervalFromScaled (97502109391523919/125000000000000000:ℚ) (6963641708992,6967233430361), powerIntervalFromScaled (106916629580432871/125000000000000000:ℚ) (7964284671406,7966868182754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (405260588753012769/500000000000000000:ℚ) (7363838583905,7367050116471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (3400605292679/10000000000000:ℚ) (2078045057341,2082702500400), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147013379264983887/250000000000000000:ℚ) (4614532860509,4619620818492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323625209282096209/1000000000000000000:ℚ) (1933380737487,1937913191368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150488547246620487/500000000000000000:ℚ) (1739485702096,1743826179436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452231979237796209/1000000000000000000:ℚ) (3147690234893,3152878983956)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18654784312258,18707972254640)⟩,⟨powerIntervalFromScaled (68597177997282697/1000000000000000000:ℚ) (201808400599,202933873516), powerIntervalFromScaled (171062201979097427/500000000000000000:ℚ) (2096441308521,2101113594911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16320387273761,16356931392213)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133064104440517303/1000000000000000000:ℚ) (529771670391,531994063461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (196290611776482697/1000000000000000000:ℚ) (933302869272,936462138512), powerIntervalFromScaled (227351492055747427/500000000000000000:ℚ) (3172773946241,3177968101112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18654784312258,18707972254640), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (34301060096740771/250000000000000000:ℚ) (553951101675,556239552841), powerIntervalFromScaled (431944822930669573/1000000000000000000:ℚ) (2944131236089,2949265372956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16320387273761,16356931392213), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496335019069573/1000000000000000000:ℚ) (708758317527,711436433536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (62234375571440771/250000000000000000:ℚ) (1319266354019,1323079471961), powerIntervalFromScaled (526367684405969573/1000000000000000000:ℚ) (3926666538143,3931900324068)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (65045780978721549/125000000000000000:ℚ) (3861623285327,3866862408558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26787217185309049/125000000000000000:ℚ) (1060586668780,1063982954327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (297784243356041411/1000000000000000000:ℚ) (1712671955998,1716983532066), powerIntervalFromScaled (74309851161334049/125000000000000000:ℚ) (4688158699850,4693221979355)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23377547443971,23468371830305)⟩,⟨powerIntervalFromScaled (333655561065095951/1000000000000000000:ℚ) (2021279584105,2025889751817), powerIntervalFromScaled (252488970081420529/500000000000000000:ℚ) (3696411856906,3701657456719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270)⟩,⟨powerIntervalFromScaled (29998783113995951/1000000000000000000:ℚ) (60494678293,60936571982), powerIntervalFromScaled (89869508929670529/500000000000000000:ℚ) (820911636493,823841070733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (407154815283795951/1000000000000000000:ℚ) (2701267545199,2706310136778), powerIntervalFromScaled (284059620260520529/500000000000000000:ℚ) (4388452627579,4393605788234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23377547443971,23468371830305), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (368306525759490937/1000000000000000000:ℚ) (2334164827970,2339008902224), powerIntervalFromScaled (136362050321600219/250000000000000000:ℚ) (4135705819539,4140912181214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660)⟩,⟨powerIntervalFromScaled (45692289278290937/1000000000000000000:ℚ) (111660365327,112377821157), powerIntervalFromScaled (50115403621025219/250000000000000000:ℚ) (962329989285,965545377711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (430913774832390937/1000000000000000000:ℚ) (2933900248943,2939031122720), powerIntervalFromScaled (149267488968825219/250000000000000000:ℚ) (4717953199921,4723006023092)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606)⟩,⟨powerIntervalFromScaled (40249586675331549/100000000000000000:ℚ) (2656361577004,2661383911582), powerIntervalFromScaled (585493565175061673/1000000000000000000:ℚ) (4585300959268,4590398252832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929)⟩,⟨powerIntervalFromScaled (6035773662711549/100000000000000000:ℚ) (167490430364,168469252249), powerIntervalFromScaled (220179383807361673/1000000000000000000:ℚ) (1103251855598,1106722569153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (45367174407121549/100000000000000000:ℚ) (3162298015095,3167489946790), powerIntervalFromScaled (625044409302661673/1000000000000000000:ℚ) (5043354473215,5048276002419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (436213488669458111/1000000000000000000:ℚ) (2986607337005,2991754481306), powerIntervalFromScaled (625102607546065943/1000000000000000000:ℚ) (5044038501870,5048959722885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440)⟩,⟨powerIntervalFromScaled (73982532947658111/1000000000000000000:ℚ) (225294107878,226515024026), powerIntervalFromScaled (238878270956265943/1000000000000000000:ℚ) (1242335921293,1246033355348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (475415750006658111/1000000000000000000:ℚ) (3385466902465,3390695753043), powerIntervalFromScaled (652028155804365943/1000000000000000000:ℚ) (5363601009575,5368364098779)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230)⟩,⟨powerIntervalFromScaled (117362419733733271/250000000000000000:ℚ) (3323760381444,3328981181910), powerIntervalFromScaled (166066086585444103/250000000000000000:ℚ) (5510843598339,5515524599137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278)⟩,⟨powerIntervalFromScaled (21638628288283271/250000000000000000:ℚ) (283161289463,284603076043), powerIntervalFromScaled (64136177111644103/250000000000000000:ℚ) (1378397588675,1382295252133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (124033314635883271/250000000000000000:ℚ) (3602484740646,3607729360283), powerIntervalFromScaled (169501812390869103/250000000000000000:ℚ) (5677699344178,5682280557612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (251097540774237231/500000000000000000:ℚ) (3666777306399,3672022968341), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (49030955685287231/500000000000000000:ℚ) (339623890442,341264744263), powerIntervalFromScaled (273165583571275177/1000000000000000000:ℚ) (1510380071037,1514453602714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (257906073008037231/500000000000000000:ℚ) (3812494042650,3817736163898), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T28Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T28Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (57013873691640771/250000000000000000:ℚ) (1161203583334,1164771635894), powerIntervalFromScaled (747115866101396209/1000000000000000000:ℚ) (6539947202007,6543905691946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (85752569379340771/250000000000000000:ℚ) (2104353075884,2109031675109), powerIntervalFromScaled (817535367922996209/1000000000000000000:ℚ) (7456846497089,7459965174393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (97335622467490771/250000000000000000:ℚ) (2530863355778,2535823280162), powerIntervalFromScaled (852549878750496209/1000000000000000000:ℚ) (7926564557528,7929189470720)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (132488360656091113/250000000000000000:ℚ) (3965690960437,3970920805659), powerIntervalFromScaled (161832432113712687/250000000000000000:ℚ) (5307396238565,5312189152570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308)⟩,⟨powerIntervalFromScaled (164107253125316113/250000000000000000:ℚ) (5416414128781,5421148428400), powerIntervalFromScaled (190514439215987687/250000000000000000:ℚ) (6731333050356,6735130561270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2441841875292,2457540248865)⟩,⟨powerIntervalFromScaled (139492691501538619/200000000000000000:ℚ) (5916570850111,5920997102278), powerIntervalFromScaled (749659118117496449/1000000000000000000:ℚ) (6572400544953,6576332292754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679)⟩,⟨powerIntervalFromScaled (148500367765258619/200000000000000000:ℚ) (6481198329653,6485204645711), powerIntervalFromScaled (795355647304696449/1000000000000000000:ℚ) (7164000401443,7167405759874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (564217633341240109/1000000000000000000:ℚ) (4344621797722,4349785705176), powerIntervalFromScaled (77622063665690071/125000000000000000:ℚ) (4995614859860,5000557570708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2441841875292,2457540248865), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571)⟩,⟨powerIntervalFromScaled (702384811461140109/1000000000000000000:ℚ) (5977479358704,5981863878391), powerIntervalFromScaled (94146446768190071/125000000000000000:ℚ) (6617304189840,6621198560236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (746275825698740109/1000000000000000000:ℚ) (6529238878036,6533206141573), powerIntervalFromScaled (99763315891677571/125000000000000000:ℚ) (7200121006083,7203491911804)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571), powerIntervalFromScaled (57501384487/102789888000:ℚ) (2786130144090,2802361255786)⟩,⟨powerIntervalFromScaled (715834989965978621/1000000000000000000:ℚ) (6144937270725,6149202525616), powerIntervalFromScaled (2898999192931933/3906250000000000:ℚ) (6476646409162,6480656399274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512)⟩,⟨powerIntervalFromScaled (759014657093378621/1000000000000000000:ℚ) (6692214789862,6696045841245), powerIntervalFromScaled (24561060490364839/31250000000000000:ℚ) (7040981586810,7044502330542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57501384487/102789888000:ℚ) (2786130144090,2802361255786), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385)⟩,⟨powerIntervalFromScaled (715505989832184417/1000000000000000000:ℚ) (6140823864546,6145092127616), powerIntervalFromScaled (741449378576262577/1000000000000000000:ℚ) (6467820999569,6471838100076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (757881595319784417/1000000000000000000:ℚ) (6677667845358,6681511286529), powerIntervalFromScaled (784558964584662577/1000000000000000000:ℚ) (7022785759022,7026323311020)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064)⟩,⟨powerIntervalFromScaled (71431049046151873/100000000000000000:ℚ) (6125884107520,6130163263178), powerIntervalFromScaled (184972790085652863/250000000000000000:ℚ) (6448031134785,6452064117088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (75578863809111873/100000000000000000:ℚ) (6650823283025,6654689469476), powerIntervalFromScaled (195551774062952863/250000000000000000:ℚ) (6992141727067,6995707434489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064), powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777)⟩,⟨powerIntervalFromScaled (356126235748256591/500000000000000000:ℚ) (6100192470928,6104490236989), powerIntervalFromScaled (73747351125953903/100000000000000000:ℚ) (6417363886211,6421421308716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (376369550106756591/500000000000000000:ℚ) (6611770220646,6615669220967), powerIntervalFromScaled (77890198182603903/100000000000000000:ℚ) (6949148301163,6952753188021)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (139082351871744511/250000000000000000:ℚ) (4256427762308,4261611378329), powerIntervalFromScaled (584143383479379907/1000000000000000000:ℚ) (4569906809999,4575008913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899)⟩,⟨powerIntervalFromScaled (177334028504069511/250000000000000000:ℚ) (6063843642657,6068167475590), powerIntervalFromScaled (734201031420379907/1000000000000000000:ℚ) (6375926417059,6380016531437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (187184128488444511/250000000000000000:ℚ) (6560621770635,6564563250794), powerIntervalFromScaled (774647517588679907/1000000000000000000:ℚ) (6893928129917,6897582782459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (274781294979504619/500000000000000000:ℚ) (4181224983859,4186423350925), powerIntervalFromScaled (144251931012790939/250000000000000000:ℚ) (4488819490027,4493945702861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116)⟩,⟨powerIntervalFromScaled (352782908236604619/500000000000000000:ℚ) (6016952560113,6021309561558), powerIntervalFromScaled (182519641839390939/250000000000000000:ℚ) (6323846043843,6327976702646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (42952161277480551/62500000000000000:ℚ) (5790602156458,5795111874846), powerIntervalFromScaled (732732254830515623/1000000000000000000:ℚ) (6357355551742,6361460193227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (45175110704743051/62500000000000000:ℚ) (6232243558078,6236444044361), powerIntervalFromScaled (770928482798815623/1000000000000000000:ℚ) (6845770764587,6849468303790)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291)⟩,⟨powerIntervalFromScaled (253411402354323787/500000000000000000:ℚ) (3716098916498,3721344287718), powerIntervalFromScaled (139255203595935907/250000000000000000:ℚ) (4264135318665,4269317315334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708)⟩,⟨powerIntervalFromScaled (337451670233473787/500000000000000000:ℚ) (5639877815788,5644482267715), powerIntervalFromScaled (179797598232135907/250000000000000000:ℚ) (6186938298228,6191172613370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (353715134534823787/500000000000000000:ℚ) (6040126441474,6044467115604), powerIntervalFromScaled (188687561239285907/250000000000000000:ℚ) (6637517294616,6641394698031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (60632687092317291/125000000000000000:ℚ) (3485981057399,3491219601803), powerIntervalFromScaled (534084815865973797/1000000000000000000:ℚ) (4010803092657,4016027700953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554)⟩,⟨powerIntervalFromScaled (82404228506842291/125000000000000000:ℚ) (5450158248679,5454873769207), powerIntervalFromScaled (702368260070073797/1000000000000000000:ℚ) (5977274184998,5981658846751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (86040910322417291/125000000000000000:ℚ) (5804018206388,5808519219559), powerIntervalFromScaled (734900541837073797/1000000000000000000:ℚ) (6384776829357,6388859993366)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (52765858769598919/125000000000000000:ℚ) (2847163471055,2852264619723), powerIntervalFromScaled (64407114853132871/125000000000000000:ℚ) (3806517801144,3811760225773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449)⟩,⟨powerIntervalFromScaled (76073105833536419/125000000000000000:ℚ) (4851071037261,4856073892809), powerIntervalFromScaled (86211445171195371/125000000000000000:ℚ) (5820782292710,5825272366184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (319511228716412769/500000000000000000:ℚ) (5208476353772,5213319694741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (1653933910973/10000000000000:ℚ) (727238939978,729960113073), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045)⟩,⟨powerIntervalFromScaled (22005255560584377/1000000000000000000:ℚ) (38520255934,38826597478), powerIntervalFromScaled (297181135224921379/1000000000000000000:ℚ) (1707621701252,1711927767155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12626186433971,12639637764420)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (234548761365221379/1000000000000000000:ℚ) (1209674064093,1213320350542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (18134118750466113/250000000000000000:ℚ) (218908480648,220103809271), powerIntervalFromScaled (54499157427240071/125000000000000000:ℚ) (2984411244949,2989557737956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54125855616533887/250000000000000000:ℚ) (1076524752331,1079949122825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12626186433971,12639637764420), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34075385662640071/125000000000000000:ℚ) (1505851890598,1509919669608)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (242414998872494803/1000000000000000000:ℚ) (1269218583100,1272957193779), powerIntervalFromScaled (450813502502996209/1000000000000000000:ℚ) (3133319194634,3138504718364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (119341714664296209/1000000000000000000:ℚ) (452101797561,454100936564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838)⟩,⟨powerIntervalFromScaled (80119955747494803/1000000000000000000:ℚ) (253026307807,254355433428), powerIntervalFromScaled (301334388303096209/1000000000000000000:ℚ) (1742494390028,1746838073332)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (331199866589213803/1000000000000000000:ℚ) (1999646543676,2004238100091), powerIntervalFromScaled (111285580736685317/250000000000000000:ℚ) (3076069168975,3081240907075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15494040666928,15525050568444)⟩,⟨powerIntervalFromScaled (1989901787713803/1000000000000000000:ℚ) (1162576212,1177681475), powerIntervalFromScaled (26697875426110317/250000000000000000:ℚ) (384544091429,386333584364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838), powerIntervalFromScaled (649651937/503872000:ℚ) (17445745065006,17490133602645)⟩,⟨powerIntervalFromScaled (182777706834713803/1000000000000000000:ℚ) (841205038929,844177515785), powerIntervalFromScaled (75824951281135317/250000000000000000:ℚ) (1759073812837,1763435030078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (177413382358329513/500000000000000000:ℚ) (2210774236588,2215533689857), powerIntervalFromScaled (18928580784051339/40000000000000000:ℚ) (3362658369382,3367884432706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15494040666928,15525050568444), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926)⟩,⟨powerIntervalFromScaled (9421087751229513/500000000000000000:ℚ) (30726963851,30981304578), powerIntervalFromScaled (5118450362943339/40000000000000000:ℚ) (500439745400,502579879304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17445745065006,17490133602645), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (107006307655129513/500000000000000000:ℚ) (1058531846995,1061924486909), powerIntervalFromScaled (13578650867979339/40000000000000000:ℚ) (2072757602615,2077410736522)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (400170950605037611/1000000000000000000:ℚ) (2634040974696,2639052838979), powerIntervalFromScaled (232520840885247427/500000000000000000:ℚ) (3278398097182,3283611940204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926), powerIntervalFromScaled (128886604519/102789888000:ℚ) (16412838014497,16450013442199)⟩,⟨powerIntervalFromScaled (57389840587337611/1000000000000000000:ℚ) (155629892572,156555784105), powerIntervalFromScaled (58164261357047427/500000000000000000:ℚ) (435570955703,437520219120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18589157652617,18641858494436)⟩,⟨powerIntervalFromScaled (267415921441437611/1000000000000000000:ℚ) (1464296189952,1468310261231), powerIntervalFromScaled (167756513968897427/500000000000000000:ℚ) (2037691026547,2042315092866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (205739203228061281/500000000000000000:ℚ) (2743151612456,2748212138285), powerIntervalFromScaled (238801865960971373/500000000000000000:ℚ) (3408185996848,3413417406049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128886604519/102789888000:ℚ) (16412838014497,16450013442199), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070)⟩,⟨powerIntervalFromScaled (32645459006661281/500000000000000000:ℚ) (187797435994,188864133681), powerIntervalFromScaled (62712469835771373/500000000000000000:ℚ) (486056831911,488155740931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18589157652617,18641858494436), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098)⟩,⟨powerIntervalFromScaled (141461440912661281/500000000000000000:ℚ) (1589601258091,1593772350333), powerIntervalFromScaled (176205040937171373/500000000000000000:ℚ) (2188875575507,2193618999936)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (422449259598308739/1000000000000000000:ℚ) (2850331378561,2855433678469), powerIntervalFromScaled (48983239327658327/100000000000000000:ℚ) (3536036028042,3541277851811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070), powerIntervalFromScaled (26223478529/20557977600:ℚ) (17041377864956,17082908135602)⟩,⟨powerIntervalFromScaled (72850029258808739/1000000000000000000:ℚ) (220288208647,221489088215), powerIntervalFromScaled (13418227089898327/100000000000000000:ℚ) (536268657374,538508952183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19373389892786,19431980231723)⟩,⟨powerIntervalFromScaled (298206944651808739/1000000000000000000:ℚ) (1716214321002,1720529749345), powerIntervalFromScaled (36908948051108327/100000000000000000:ℚ) (2341396121503,2346244861543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (433081031302882697/1000000000000000000:ℚ) (2955418639895,2960556318000), powerIntervalFromScaled (501724973388532937/1000000000000000000:ℚ) (3661778531352,3667024170210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (17041377864956,17082908135602), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476)⟩,⟨powerIntervalFromScaled (80064731323982697/1000000000000000000:ℚ) (252772307420,254100462444), powerIntervalFromScaled (142597861127432937/1000000000000000000:ℚ) (585953624469,588327197612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19373389892786,19431980231723), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (313265934106982697/1000000000000000000:ℚ) (1843896482601,1848343962701), powerIntervalFromScaled (385548852097132937/1000000000000000000:ℚ) (2495023157280,2499963648447)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (88674259026561309/200000000000000000:ℚ) (3058258747203,3063425888209), powerIntervalFromScaled (513278837202869573/1000000000000000000:ℚ) (3785250434276,3790493829947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17682773252031,17728857324585)⟩,⟨powerIntervalFromScaled (17386526594681309/200000000000000000:ℚ) (284964941591,286413320596), powerIntervalFromScaled (150669111937669573/1000000000000000000:ℚ) (634881724768,637380654482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20175261670088,20240024997684)⟩,⟨powerIntervalFromScaled (65619544749321309/200000000000000000:ℚ) (1972423282437,1976990943444), powerIntervalFromScaled (401785879247569573/1000000000000000000:ℚ) (2649539006315,2654558168993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2266588373639519/5000000000000000:ℚ) (3158703680066,3163894837593), powerIntervalFromScaled (524491404585004853/1000000000000000000:ℚ) (3906294937019,3911530560904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17682773252031,17728857324585), powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605)⟩,⟨powerIntervalFromScaled (467256962662019/5000000000000000:ℚ) (316616556140,318178054086), powerIntervalFromScaled (158393479301004853/1000000000000000000:ℚ) (682842494380,685459066844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20175261670088,20240024997684), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1713501171690519/5000000000000000:ℚ) (2101583006943,2106259400751), powerIntervalFromScaled (417798296531704853/1000000000000000000:ℚ) (2804736605764,2809821849734)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (59524394731132353/125000000000000000:ℚ) (3393554486817,3398784273049), powerIntervalFromScaled (517013346732165429/1000000000000000000:ℚ) (3825433334446,3830674753130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605), powerIntervalFromScaled (270042543731/205579776000:ℚ) (18172281088733,18221912794253)⟩,⟨powerIntervalFromScaled (14112003992907353/125000000000000000:ℚ) (416976772820,418868861761), powerIntervalFromScaled (149169237449565429/1000000000000000000:ℚ) (625696704566,628172525477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20788278888653,20857860606160)⟩,⟨powerIntervalFromScaled (46293593495282353/125000000000000000:ℚ) (2353041288715,2357897475577), powerIntervalFromScaled (412764018640265429/1000000000000000000:ℚ) (2755644672257,2760710370315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (60129231447146023/125000000000000000:ℚ) (3443898642661,3449133638102), powerIntervalFromScaled (522234490626090953/1000000000000000000:ℚ) (3881834679878,3887072310548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (270042543731/205579776000:ℚ) (18172281088733,18221912794253), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549)⟩,⟨powerIntervalFromScaled (14502044435633523/125000000000000000:ℚ) (433869423053,435813502406), powerIntervalFromScaled (152642813896790953/1000000000000000000:ℚ) (647032125952,649561333944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20788278888653,20857860606160), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940)⟩,⟨powerIntervalFromScaled (47202016934633523/125000000000000000:ℚ) (2420599490739,2425497271068), powerIntervalFromScaled (420458230835890953/1000000000000000000:ℚ) (2830784521719,2835879637897)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (60723185029698787/125000000000000000:ℚ) (3493562491853,3498801598412), powerIntervalFromScaled (527368690324926843/1000000000000000000:ℚ) (3937548481835,3942781224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549), powerIntervalFromScaled (272273331857/205579776000:ℚ) (18502658410863,18554718858357)⟩,⟨powerIntervalFromScaled (14881040079473787/125000000000000000:ℚ) (450483725504,452478021244), powerIntervalFromScaled (156028067070426843/1000000000000000000:ℚ) (668039508254,670620300262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940), powerIntervalFromScaled (144872381951/102789888000:ℚ) (21202501628872,21275386444711)⟩,⟨powerIntervalFromScaled (48103161490711287/125000000000000000:ℚ) (2488205577921,2493142289701), powerIntervalFromScaled (428094825705826843/1000000000000000000:ℚ) (2905985169272,2911106880571)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (122612440636565771/250000000000000000:ℚ) (3542529630234,3547771805136), powerIntervalFromScaled (133103910982438597/250000000000000000:ℚ) (3992557474536,3997784288434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (272273331857/205579776000:ℚ) (18502658410863,18554718858357), powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316)⟩,⟨powerIntervalFromScaled (30497912561865771/250000000000000000:ℚ) (466798274015,468841027588), powerIntervalFromScaled (39831174852563597/250000000000000000:ℚ) (688697995763,691328594547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (21202501628872,21275386444711), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (97993993012090771/250000000000000000:ℚ) (2555837072549,2560810109753), powerIntervalFromScaled (108918384926363597/250000000000000000:ℚ) (2981223950782,2986369494437)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (495026419928581173/1000000000000000000:ℚ) (3590784000683,3596028255623), powerIntervalFromScaled (67171881555721549/125000000000000000:ℚ) (4046844731956,4052064636390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18836272647805,18890813168859)⟩,⟨powerIntervalFromScaled (124846069851681173/1000000000000000000:ℚ) (482792664837,484882133930), powerIntervalFromScaled (20316552028659049/125000000000000000:ℚ) (708987564852,711666219153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21621168921162,21697430126773)⟩,⟨powerIntervalFromScaled (399067933128781173/1000000000000000000:ℚ) (2623472011103,2628478823701), powerIntervalFromScaled (55399264002584049/125000000000000000:ℚ) (3056478681967,3061645355404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (499515176466643383/1000000000000000000:ℚ) (3638309886913,3643555287191), powerIntervalFromScaled (21689864788961781/40000000000000000:ℚ) (4100393661903,4105605734279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18836272647805,18890813168859), powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225)⟩,⟨powerIntervalFromScaled (127611307607943383/1000000000000000000:ℚ) (498447438281,500581897389), powerIntervalFromScaled (6626037026245781/40000000000000000:ℚ) (728888983424,731613968002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21621168921162,21697430126773), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779)⟩,⟨powerIntervalFromScaled (406100934943643383/1000000000000000000:ℚ) (2691088921716,2696127015646), powerIntervalFromScaled (18026251380461781/40000000000000000:ℚ) (3131727638529,3136912799291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739)⟩,⟨powerIntervalFromScaled (503915758847325761/1000000000000000000:ℚ) (3685091907605,3690337571259), powerIntervalFromScaled (547030052406814823/1000000000000000000:ℚ) (4153188000434,4158391375679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19173128821893,19230201096481)⟩,⟨powerIntervalFromScaled (130287094251325761/1000000000000000000:ℚ) (513744026973,515921767789), powerIntervalFromScaled (168679938581014823/1000000000000000000:ℚ) (748383774429,751153389993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779), powerIntervalFromScaled (147470989699/102789888000:ℚ) (22044288311919,22123999727269)⟩,⟨powerIntervalFromScaled (413074739711925761/1000000000000000000:ℚ) (2758666803242,2763733740344), powerIntervalFromScaled (458059801659814823/1000000000000000000:ℚ) (3206949537677,3212150603318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (63528487039049653/125000000000000000:ℚ) (3731115010892,3736360107808), powerIntervalFromScaled (275862529936725439/500000000000000000:ℚ) (4205211806566,4210405676261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19173128821893,19230201096481), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532)⟩,⟨powerIntervalFromScaled (16609145380487153/125000000000000000:ℚ) (528664709860,530884041509), powerIntervalFromScaled (85809584300625439/500000000000000000:ℚ) (767454182961,770266755992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (22044288311919,22123999727269), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (52498639005812153/125000000000000000:ℚ) (2826185105800,2831278503718), powerIntervalFromScaled (232702205257675439/500000000000000000:ℚ) (3282123520867,3287337968823)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325)⟩,⟨powerIntervalFromScaled (51245132061008843/100000000000000000:ℚ) (3776364469147,3781608220166), powerIntervalFromScaled (556331354188504101/1000000000000000000:ℚ) (4256449457302,4261633068793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19513231922509,19572887977141)⟩,⟨powerIntervalFromScaled (13536924972548843/100000000000000000:ℚ) (543192571189,545451820324), powerIntervalFromScaled (174468331970104101/1000000000000000000:ℚ) (786083146530,788937029024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22471867293399,22555103263904)⟩,⟨powerIntervalFromScaled (42684381890758843/100000000000000000:ℚ) (2893623712677,2898741244728), powerIntervalFromScaled (472689860646404101/1000000000000000000:ℚ) (3357229137705,3362454505133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (64573220743544023/125000000000000000:ℚ) (3820825874078,3826067550093), powerIntervalFromScaled (22433946002011907/40000000000000000:ℚ) (4306885642899,4312058298410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19513231922509,19572887977141), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943)⟩,⟨powerIntervalFromScaled (17221886558469023/125000000000000000:ℚ) (557311463851,559608974635), powerIntervalFromScaled (7089085901835907/40000000000000000:ℚ) (804254268159,807147837286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22471867293399,22555103263904), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383)⟩,⟨powerIntervalFromScaled (54204828694594023/125000000000000000:ℚ) (2960962923441,2966102318455), powerIntervalFromScaled (19196636163595907/40000000000000000:ℚ) (3432246330881,3437480214477)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449)⟩,⟨powerIntervalFromScaled (520630968947536613/1000000000000000000:ℚ) (3864485132087,3869724053119), powerIntervalFromScaled (565276664742131581/1000000000000000000:ℚ) (4356505362436,4361666418158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19856586906562,19918879112458)⟩,⟨powerIntervalFromScaled (140090431827736613/1000000000000000000:ℚ) (571005976556,573340110528), powerIntervalFromScaled (179895336743031581/1000000000000000000:ℚ) (821951792000,824883449695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066)⟩,⟨powerIntervalFromScaled (440373315511836613/1000000000000000000:ℚ) (3028183438174,3033342480318), powerIntervalFromScaled (487082295303831581/1000000000000000000:ℚ) (3507155422069,3512395477863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (524586668597841411/1000000000000000000:ℚ) (3907328459919,3912563994195), powerIntervalFromScaled (113923023616860509/200000000000000000:ℚ) (4405293919599,4410442784782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19856586906562,19918879112458), powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110)⟩,⟨powerIntervalFromScaled (142315010704341411/1000000000000000000:ℚ) (584261404398,586630540248), powerIntervalFromScaled (36494524696920509/200000000000000000:ℚ) (839160581219,842128753698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (447047650505441411/1000000000000000000:ℚ) (3095266342763,3100442871330), powerIntervalFromScaled (98837758224180509/200000000000000000:ℚ) (3581937098706,3587181041839)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554)⟩,⟨powerIntervalFromScaled (132113151553567983/250000000000000000:ℚ) (3949342380536,3954573943551), powerIntervalFromScaled (286931866193870529/500000000000000000:ℚ) (4453236918721,4458373054748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20203198698956,20268179770240)⟩,⟨powerIntervalFromScaled (36112143573717983/250000000000000000:ℚ) (597063722409,599466255669), powerIntervalFromScaled (92479367078170529/500000000000000000:ℚ) (855866097900,858869235133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710)⟩,⟨powerIntervalFromScaled (113415352610342983/250000000000000000:ℚ) (3162193095096,3167385004276), powerIntervalFromScaled (250617575351670529/500000000000000000:ℚ) (3656572401588,3661818006068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (532228525395374201/1000000000000000000:ℚ) (3990513719252,3995740772819), powerIntervalFromScaled (115604446481632233/200000000000000000:ℚ) (4500320261029,4505443180477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20203198698956,20268179770240), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119)⟩,⟨powerIntervalFromScaled (146490870052874201/1000000000000000000:ℚ) (609399561801,611833904452), powerIntervalFromScaled (37470679512132233/200000000000000000:ℚ) (872054384797,875090959913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (460214373354774201/1000000000000000000:ℚ) (3228945512157,3234150750791), powerIntervalFromScaled (101644227099812233/200000000000000000:ℚ) (3731042713217,3736287811660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249)⟩,⟨powerIntervalFromScaled (107182834396379523/200000000000000000:ℚ) (4030829600076,4036051651376), powerIntervalFromScaled (145522586325497793/250000000000000000:ℚ) (4546530141104,4551639406808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20553072193049,20620795184966)⟩,⟨powerIntervalFromScaled (29688329529699523/200000000000000000:ℚ) (621256188598,623720768618), powerIntervalFromScaled (47414086218422793/250000000000000000:ℚ) (887712048741,890780557388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218)⟩,⟨powerIntervalFromScaled (93341263874479523/200000000000000000:ℚ) (3295505757906,3300722329216), powerIntervalFromScaled (128786627299722793/250000000000000000:ℚ) (3805329746838,3810572230186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (539509294017195951/1000000000000000000:ℚ) (4070277442291,4075494042901), powerIntervalFromScaled (73258475073036717/125000000000000000:ℚ) (4591853043565,4596948267659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20553072193049,20620795184966), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962)⟩,⟨powerIntervalFromScaled (150300658927395951/1000000000000000000:ℚ) (632621484417,635114745255), powerIntervalFromScaled (23983413700336717/125000000000000000:ℚ) (902826245563,905925205230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (473137030673895951/1000000000000000000:ℚ) (3361856331898,3367082293207), powerIntervalFromScaled (65251379711899217/125000000000000000:ℚ) (3879415536121,3884653353354)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680)⟩,⟨powerIntervalFromScaled (543013641707819909/1000000000000000000:ℚ) (4108844957212,4114055702137), powerIntervalFromScaled (147488582521525219/250000000000000000:ℚ) (4636275739907,4641356582865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262)⟩,⟨powerIntervalFromScaled (152067657873319909/1000000000000000000:ℚ) (643483929197,646004329202), powerIntervalFromScaled (48496506886075219/250000000000000000:ℚ) (917384666397,920512615679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238)⟩,⟨powerIntervalFromScaled (479506291454219909/1000000000000000000:ℚ) (3427980058592,3433213521018), powerIntervalFromScaled (132203622260475219/250000000000000000:ℚ) (3953282425441,3958513583268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680), powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713)⟩,⟨powerIntervalFromScaled (17075842730816393/31250000000000000:ℚ) (4146520145167,4151724671854), powerIntervalFromScaled (118749933582872781/200000000000000000:ℚ) (4679785285556,4684851455220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010)⟩,⟨powerIntervalFromScaled (1201112504453317/7812500000000000:ℚ) (653832585691,656378597480), powerIntervalFromScaled (39202447348812781/200000000000000000:ℚ) (931375525236,934531023076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (3795420999122067/7812500000000000:ℚ) (3493860077282,3499099205428), powerIntervalFromScaled (107111326682932781/200000000000000000:ℚ) (4026913060706,4032135623244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900)⟩,⟨powerIntervalFromScaled (549749025473591811/1000000000000000000:ℚ) (4183291292648,4188489279996), powerIntervalFromScaled (597453550411843821/1000000000000000000:ℚ) (4722369017072,4727420267674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010), powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354)⟩,⟨powerIntervalFromScaled (155324645164891811/1000000000000000000:ℚ) (663657085562,666227195345), powerIntervalFromScaled (197945677457243821/1000000000000000000:ℚ) (944787547657,947969172545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508)⟩,⟨powerIntervalFromScaled (492059608091691811/1000000000000000000:ℚ) (3559479832615,3564722844236), powerIntervalFromScaled (542237243072643821/1000000000000000000:ℚ) (4100290380692,4105502469137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (552979572444390937/1000000000000000000:ℚ) (4219146969646,4224338137004), powerIntervalFromScaled (37566607257455029/62500000000000000:ℚ) (4764014549548,4769050680718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459)⟩,⟨powerIntervalFromScaled (156814151833090937/1000000000000000000:ℚ) (672947616945,675540323809), powerIntervalFromScaled (12486630756936279/62500000000000000:ℚ) (957609960618,960816309755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (498243242092890937/1000000000000000000:ℚ) (3624823065656,3630068231317), powerIntervalFromScaled (34303505770142529/62500000000000000:ℚ) (4173397608880,4178597401159)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856)⟩,⟨powerIntervalFromScaled (539396321190702219/1000000000000000000:ℚ) (4069036004730,4074252785204), powerIntervalFromScaled (624614846700061673/1000000000000000000:ℚ) (5038306541233,5043230340697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784)⟩,⟨powerIntervalFromScaled (141488637142902219/1000000000000000000:ℚ) (579326227451,581682382355), powerIntervalFromScaled (219787808192861673/1000000000000000000:ℚ) (1100395029603,1103860834120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (487642536192602219/1000000000000000000:ℚ) (3513032859939,3518273302907), powerIntervalFromScaled (578508601446461673/1000000000000000000:ℚ) (4505837156784,4510958481537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (54504646477881549/100000000000000000:ℚ) (4131269621273,4136476724040), powerIntervalFromScaled (631547821832449447/1000000000000000000:ℚ) (5119971448827,5124857640941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171)⟩,⟨powerIntervalFromScaled (14365059903881549/100000000000000000:ℚ) (592265340988,594655403115), powerIntervalFromScaled (223168177745549447/1000000000000000000:ℚ) (1125133559912,1128641525800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (49934627838741549/100000000000000000:ℚ) (3636518090148,3641763463365), powerIntervalFromScaled (591665206116649447/1000000000000000000:ℚ) (4655873357388,4660947662847)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621)⟩,⟨powerIntervalFromScaled (550325591223378687/1000000000000000000:ℚ) (4189683531660,4194880335123), powerIntervalFromScaled (638110070974365943/1000000000000000000:ℚ) (5197647603342,5202496302971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943)⟩,⟨powerIntervalFromScaled (145436694761278687/1000000000000000000:ℚ) (603022275291,605440218372), powerIntervalFromScaled (226172660406565943/1000000000000000000:ℚ) (1147265409124,1150810435349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (510797234127678687/1000000000000000000:ℚ) (3758622340952,3763866712278), powerIntervalFromScaled (604571616611065943/1000000000000000000:ℚ) (4804544365172,4809565284031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (555231853730558111/1000000000000000000:ℚ) (4244201607551,4249387751479), powerIntervalFromScaled (322149796278915417/500000000000000000:ℚ) (5271246941715,5276058590811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980)⟩,⟨powerIntervalFromScaled (146845106059058111/1000000000000000000:ℚ) (611547246127,613987090167), powerIntervalFromScaled (114399642197615417/500000000000000000:ℚ) (1166724199937,1170301306563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (521993818879158111/1000000000000000000:ℚ) (3879229141576,3884466973094), powerIntervalFromScaled (308613054944665417/500000000000000000:ℚ) (4951727651471,4956689261581)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805)⟩,⟨powerIntervalFromScaled (27988171712100491/50000000000000000:ℚ) (4294752079234,4299927447690), powerIntervalFromScaled (162528604074819103/250000000000000000:ℚ) (5340685568063,5345460919016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129)⟩,⟨powerIntervalFromScaled (7393702152175491/50000000000000000:ℚ) (617798961800,620254758689), powerIntervalFromScaled (57761527207919103/250000000000000000:ℚ) (1183450509819,1187054821490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (26646723733785491/50000000000000000:ℚ) (3998225988721,4003452130083), powerIntervalFromScaled (157406747985494103/250000000000000000:ℚ) (5097304402798,5102201220546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165)⟩,⟨powerIntervalFromScaled (140979635632533271/250000000000000000:ℚ) (4341267493946,4346432197968), powerIntervalFromScaled (655552602205734767/1000000000000000000:ℚ) (5405883708634,5410623807379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600)⟩,⟨powerIntervalFromScaled (37130435822783271/250000000000000000:ℚ) (621744530413,624210348853), powerIntervalFromScaled (232911222749234767/1000000000000000000:ℚ) (1197391765438,1201018494300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (135904417312708271/250000000000000000:ℚ) (4115504165259,4120713846770), powerIntervalFromScaled (641772596833934767/1000000000000000000:ℚ) (5241159363008,5245986336472)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165), powerIntervalFromScaled (165195501809/102789888000:ℚ) (28264723155405,28399141674078)⟩,⟨powerIntervalFromScaled (283847707667325261/500000000000000000:ℚ) (4383684682326,4388839042367), powerIntervalFromScaled (660612239625675177/1000000000000000000:ℚ) (5466765673770,5471471842661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600), powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364)⟩,⟨powerIntervalFromScaled (74393235493975261/500000000000000000:ℚ) (623359426289,625829336157), powerIntervalFromScaled (234392744154275177/1000000000000000000:ℚ) (1208502170080,1212146598185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (277020947605525261/500000000000000000:ℚ) (4230958576911,4236147402385), powerIntervalFromScaled (653661285793875177/1000000000000000000:ℚ) (5383180690176,5387933192068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (28264723155405,28399141674078), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (285546157770137231/500000000000000000:ℚ) (4421944732602,4427089260728), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (74333258056987231/500000000000000000:ℚ) (622627513062,625095569328), powerIntervalFromScaled (47097763825731943/200000000000000000:ℚ) (1216742661840,1220400123091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (282102834624387231/500000000000000000:ℚ) (4344487604818,4349651544211), powerIntervalFromScaled (133058289269091943/200000000000000000:ℚ) (5523259826538,5527933646977)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T28Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T28Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T28Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T28Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T28Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T28Pack4Fast.wy smallRowParametersB9T28Pack4Fast.wz smallRowParametersB9T28Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T29Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7627763273129/8000000000000:ℚ),(5244555273129/8000000000000:ℚ),(-19423/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (195338531311391113/250000000000000000:ℚ) (6981038195045,6984614057134), powerIntervalFromScaled (119611353108415071/125000000000000000:ℚ) (9378292111300,9379149899767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574)⟩,⟨powerIntervalFromScaled (205155848718666113/250000000000000000:ℚ) (7497909472465,7500986627486), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356)⟩,⟨powerIntervalFromScaled (188144725199116113/250000000000000000:ℚ) (6609720665195,6613621378578), powerIntervalFromScaled (116463399811577571/125000000000000000:ℚ) (9020940180332,9022264709578)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574), powerIntervalFromScaled (310303069/1027898880:ℚ) (717197045399,725838724967)⟩,⟨powerIntervalFromScaled (923487243047878621/1000000000000000000:ℚ) (8905246053351,8906717412721), powerIntervalFromScaled (960895967985162577/1000000000000000000:ℚ) (9435524316276,9436305533454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939)⟩,⟨powerIntervalFromScaled (849279118750678621/1000000000000000000:ℚ) (7882307797187,7884980961062), powerIntervalFromScaled (893281953639162577/1000000000000000000:ℚ) (8484161120664,8486148616030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (717197045399,725838724967), powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079)⟩,⟨powerIntervalFromScaled (93234444496001873/100000000000000000:ℚ) (9029928823914,9031241856712), powerIntervalFromScaled (96870134017673903/100000000000000000:ℚ) (9547373638420,9548003788436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397)⟩,⟨powerIntervalFromScaled (85188905292821873/100000000000000000:ℚ) (7917616641417,7920251338454), powerIntervalFromScaled (89490952844763903/100000000000000000:ℚ) (8506687346706,8508647971227)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445)⟩,⟨powerIntervalFromScaled (222389851365419511/250000000000000000:ℚ) (8432710154847,8434758704887), powerIntervalFromScaled (912174847227279907/1000000000000000000:ℚ) (8746794257652,8748463235292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079), powerIntervalFromScaled (17464109261/51394944000:ℚ) (930459112938,940556812320)⟩,⟨powerIntervalFromScaled (236336091893544511/250000000000000000:ℚ) (9213909473133,9214984415593), powerIntervalFromScaled (964132893905679907/1000000000000000000:ℚ) (9481858624083,9482577488338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314)⟩,⟨powerIntervalFromScaled (215433855593694511/250000000000000000:ℚ) (8051268894754,8053755964345), powerIntervalFromScaled (884075019612879907/1000000000000000000:ℚ) (8357087075320,8359224552333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (443722154821254619/500000000000000000:ℚ) (8403520234544,8405603224557), powerIntervalFromScaled (227482148062565939/250000000000000000:ℚ) (8715437431944,8717145035394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (930459112938,940556812320), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358)⟩,⟨powerIntervalFromScaled (473446526924504619/500000000000000000:ℚ) (9235904590090,9236950716624), powerIntervalFromScaled (241357548109790939/250000000000000000:ℚ) (9500448497624,9501142254494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314), powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067)⟩,⟨powerIntervalFromScaled (430055655389054619/500000000000000000:ℚ) (8029175327558,8031687020182), powerIntervalFromScaled (220551923391940939/250000000000000000:ℚ) (8331387676212,8333555152468)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085)⟩,⟨powerIntervalFromScaled (55268524688330551/62500000000000000:ℚ) (8360135437484,8362269348634), powerIntervalFromScaled (22666405181818357/25000000000000000:ℚ) (8669819471073,8671582980562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1089585152098,1100619649330)⟩,⟨powerIntervalFromScaled (59220660024299301/62500000000000000:ℚ) (9244963510894,9245997747603), powerIntervalFromScaled (24145591019688357/25000000000000000:ℚ) (9506088742116,9506774871063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067), powerIntervalFromScaled (24648527087/51394944000:ℚ) (1985707451334,2000352621692)⟩,⟨powerIntervalFromScaled (53597328947036801/62500000000000000:ℚ) (7994469919752,7997020116355), powerIntervalFromScaled (21985404670625857/25000000000000000:ℚ) (8293015386684,8295227445309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (5500741266934937/6250000000000000:ℚ) (8302665626078,8304866496431), powerIntervalFromScaled (902360973979815623/1000000000000000000:ℚ) (8610056752420,8611892985545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1089585152098,1100619649330), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (2960188801575281/3125000000000000:ℚ) (9241124446358,9242163723378), powerIntervalFromScaled (965317159325115623/1000000000000000000:ℚ) (9498828315326,9499524262466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (1985707451334,2000352621692), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630)⟩,⟨powerIntervalFromScaled (2668991469344031/3125000000000000:ℚ) (7947258330044,7949860561173), powerIntervalFromScaled (875704929401515623/1000000000000000000:ℚ) (8242086205051,8244357044643)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (16379004919/34263296000:ℚ) (1971552859397,1986158218590)⟩,⟨powerIntervalFromScaled (437457108239373787/500000000000000000:ℚ) (8231248053773,8233531344734), powerIntervalFromScaled (897046565734437787/1000000000000000000:ℚ) (8536293134307,8538218313917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1262503440544,1274435548074)⟩,⟨powerIntervalFromScaled (473043241765173787/500000000000000000:ℚ) (9224447275703,9225508421841), powerIntervalFromScaled (963915048555937787/1000000000000000000:ℚ) (9478738089270,9479461163022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2223296878512,2238544084930)⟩,⟨powerIntervalFromScaled (424837814922373787/500000000000000000:ℚ) (7887668863033,7890336200824), powerIntervalFromScaled (871078703392437787/1000000000000000000:ℚ) (8178738901015,8181082228851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (1971552859397,1986158218590), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (868686887918314749/1000000000000000000:ℚ) (8146047712610,8148428176091), powerIntervalFromScaled (222679269678035907/250000000000000000:ℚ) (8448700350345,8450729973222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1262503440544,1274435548074), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284)⟩,⟨powerIntervalFromScaled (944012980392814749/1000000000000000000:ℚ) (9195013679526,9196113317811), powerIntervalFromScaled (240405505149360907/250000000000000000:ℚ) (9445911055586,9446678323238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2223296878512,2238544084930), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078)⟩,⟨powerIntervalFromScaled (844356974913414749/1000000000000000000:ℚ) (7815852720673,7818597671905), powerIntervalFromScaled (216385669200160907/250000000000000000:ℚ) (8103135325047,8105564251426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2242927569147,2258219165382)⟩,⟨powerIntervalFromScaled (107680083421492291/125000000000000000:ℚ) (8047257788003,8049749334345), powerIntervalFromScaled (883377070340245883/1000000000000000000:ℚ) (8347478523472,8349627229857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1449400022807,1462180690855)⟩,⟨powerIntervalFromScaled (117630564353079791/125000000000000000:ℚ) (9152927363077,9154081807231), powerIntervalFromScaled (958443237968645883/1000000000000000000:ℚ) (9400462638401,9401290823603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078), powerIntervalFromScaled (5449426967/10278988800:ℚ) (2475602862327,2491362778584)⟩,⟨powerIntervalFromScaled (104765788256467291/125000000000000000:ℚ) (7731984344337,7734818744587), powerIntervalFromScaled (859102444408345883/1000000000000000000:ℚ) (8015460822052,8017987755827)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2242927569147,2258219165382), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (42659002091919629/50000000000000000:ℚ) (7935100235199,7937715801898), powerIntervalFromScaled (875031606937673797/1000000000000000000:ℚ) (8232856819806,8235138263825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1449400022807,1462180690855), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (46859306079584629/50000000000000000:ℚ) (9098314383987,9099539535823), powerIntervalFromScaled (954384361571673797/1000000000000000000:ℚ) (9342531135599,9343436516770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5449426967/10278988800:ℚ) (2475602862327,2491362778584), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441)⟩,⟨powerIntervalFromScaled (41549451580419629/50000000000000000:ℚ) (7636261860980,7639196769930), powerIntervalFromScaled (851764077619673797/1000000000000000000:ℚ) (7915924768760,7918561314110)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2686043037809,2702140383483)⟩,⟨powerIntervalFromScaled (103578936858111419/125000000000000000:ℚ) (7604725685661,7607693334627), powerIntervalFromScaled (870117132132239909/1000000000000000000:ℚ) (8165591270209,8167949555532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340)⟩,⟨powerIntervalFromScaled (115227201997398919/125000000000000000:ℚ) (8881803673098,8883304524018), powerIntervalFromScaled (953882419443439909/1000000000000000000:ℚ) (9335374823066,9336289704890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441), powerIntervalFromScaled (14598045323/25697472000:ℚ) (2881970118512,2898313972258)⟩,⟨powerIntervalFromScaled (101126766998423919/125000000000000000:ℚ) (7343903080091,7347134298530), powerIntervalFromScaled (847964994878839909/1000000000000000000:ℚ) (7864548232305,7867240659114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2686043037809,2702140383483), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (403057288639368773/500000000000000000:ℚ) (7305594720946,7308863551626), powerIntervalFromScaled (105932591054845371/125000000000000000:ℚ) (7857736720479,7860436520265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (454492497490118773/500000000000000000:ℚ) (8702275723468,8703999491903), powerIntervalFromScaled (117553900854382871/125000000000000000:ℚ) (9144239551275,9145405274668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/25697472000:ℚ) (2881970118512,2898313972258), powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810)⟩,⟨powerIntervalFromScaled (394756236415518773/500000000000000000:ℚ) (7087465483116,7090942984141), powerIntervalFromScaled (103483502546057871/125000000000000000:ℚ) (7594521653067,7597499855764)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (405260588753012769/500000000000000000:ℚ) (7363838583905,7367050116471)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (2718637372189/5000000000000:ℚ) (4116715094962,4121924581449), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (3400605292679/10000000000000:ℚ) (2078045057341,2082702500400), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (214818734515484377/1000000000000000000:ℚ) (1064344621268,1067747559421), powerIntervalFromScaled (198073736994158887/250000000000000000:ℚ) (7123878688285,7127322011799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147013379264983887/250000000000000000:ℚ) (4614532860509,4619620818492)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323625209282096209/1000000000000000000:ℚ) (1933380737487,1937913191368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (175108133525803791/1000000000000000000:ℚ) (790285639113,793148752881), powerIntervalFromScaled (282213805341420487/500000000000000000:ℚ) (4346977179006,4352140524909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150488547246620487/500000000000000000:ℚ) (1739485702096,1743826179436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262744310972847427/500000000000000000:ℚ) (3917118032014,3922352698218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (35673801441552573/500000000000000000:ℚ) (213701873674,214876142271), powerIntervalFromScaled (132811980401309229/250000000000000000:ℚ) (3979808686238,3985036970790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128020067017047427/500000000000000000:ℚ) (1374450398014,1378342532304)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (65045780978721549/125000000000000000:ℚ) (3861623285327,3866862408558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (16140027423578451/125000000000000000:ℚ) (507055571489,509214468548), powerIntervalFromScaled (388511021081258589/1000000000000000000:ℚ) (2522994392267,2527950112307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26787217185309049/125000000000000000:ℚ) (1060586668780,1063982954327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (269213902804990937/1000000000000000000:ℚ) (1478658978664,1482691800697), powerIntervalFromScaled (303637993350320529/500000000000000000:ℚ) (4835881558515,4840890381338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (48642291989829471/500000000000000000:ℚ) (335709532038,337337046254), powerIntervalFromScaled (375416955899309063/1000000000000000000:ℚ) (2400092534587,2404977977091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131144699949170529/500000000000000000:ℚ) (1423586355630,1427546180894)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606)⟩,⟨powerIntervalFromScaled (40249586675331549/100000000000000000:ℚ) (2656361577004,2661383911582), powerIntervalFromScaled (585493565175061673/1000000000000000000:ℚ) (4585300959268,4590398252832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387)⟩,⟨powerIntervalFromScaled (147518592546838327/1000000000000000000:ℚ) (615637027902,618087318334), powerIntervalFromScaled (29652075616678451/100000000000000000:ℚ) (1702097241554,1706397255501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929)⟩,⟨powerIntervalFromScaled (6035773662711549/100000000000000000:ℚ) (167490430364,168469252249), powerIntervalFromScaled (220179383807361673/1000000000000000000:ℚ) (1103251855598,1106722569153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (436213488669458111/1000000000000000000:ℚ) (2986607337005,2991754481306), powerIntervalFromScaled (625102607546065943/1000000000000000000:ℚ) (5044038501870,5048959722885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (136973743396834057/1000000000000000000:ℚ) (552596071188,554880860929), powerIntervalFromScaled (290891160483141889/1000000000000000000:ℚ) (1655231023128,1659478658558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440)⟩,⟨powerIntervalFromScaled (73982532947658111/1000000000000000000:ℚ) (225294107878,226515024026), powerIntervalFromScaled (238878270956265943/1000000000000000000:ℚ) (1242335921293,1246033355348)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230)⟩,⟨powerIntervalFromScaled (117362419733733271/250000000000000000:ℚ) (3323760381444,3328981181910), powerIntervalFromScaled (166066086585444103/250000000000000000:ℚ) (5510843598339,5515524599137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (31872738186980897/250000000000000000:ℚ) (497762822559,499895329015), powerIntervalFromScaled (71585617308816729/250000000000000000:ℚ) (1617664289756,1621868575540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278)⟩,⟨powerIntervalFromScaled (21638628288283271/250000000000000000:ℚ) (283161289463,284603076043), powerIntervalFromScaled (64136177111644103/250000000000000000:ℚ) (1378397588675,1382295252133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (251097540774237231/500000000000000000:ℚ) (3666777306399,3672022968341), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (141443017497062769/500000000000000000:ℚ) (1589299711846,1593470443597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (49030955685287231/500000000000000000:ℚ) (339623890442,341264744263), powerIntervalFromScaled (273165583571275177/1000000000000000000:ℚ) (1510380071037,1514453602714)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T29Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T29Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980), powerIntervalFromScaled (1434252433/3212184000:ℚ) (1696740388108,1710476633798)⟩,⟨powerIntervalFromScaled (89014536445340771/250000000000000000:ℚ) (2221958588200,2226726108393), powerIntervalFromScaled (305901337217897427/500000000000000000:ℚ) (4888477730019,4893465601737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (4817460677/12848736000:ℚ) (1155332790280,1166722361840)⟩,⟨powerIntervalFromScaled (102608393244290771/250000000000000000:ℚ) (2733011460859,2738067728968), powerIntervalFromScaled (330990168798947427/500000000000000000:ℚ) (5483264491634,5487961298899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (212883897207529513/500000000000000000:ℚ) (2883004516576,2888118398319), powerIntervalFromScaled (674605011741596209/1000000000000000000:ℚ) (5636246818508,5640853482448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/3212184000:ℚ) (1696740388108,1710476633798), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (243507777663029513/500000000000000000:ℚ) (3506455464510,3511695473260), powerIntervalFromScaled (712588170008496209/1000000000000000000:ℚ) (6104380910790,6108675653340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/12848736000:ℚ) (1155332790280,1166722361840), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (270361288582929513/500000000000000000:ℚ) (4083617467563,4088832101412), powerIntervalFromScaled (766728929791296209/1000000000000000000:ℚ) (6791518621993,6795263897692)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (132488360656091113/250000000000000000:ℚ) (3965690960437,3970920805659), powerIntervalFromScaled (161832432113712687/250000000000000000:ℚ) (5307396238565,5312189152570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639)⟩,⟨powerIntervalFromScaled (151215380192041113/250000000000000000:ℚ) (4807900605139,4812920242388), powerIntervalFromScaled (177122041428987687/250000000000000000:ℚ) (6053287790631,6057619135444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308)⟩,⟨powerIntervalFromScaled (164107253125316113/250000000000000000:ℚ) (5416414128781,5421148428400), powerIntervalFromScaled (190514439215987687/250000000000000000:ℚ) (6731333050356,6735130561270)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639), powerIntervalFromScaled (2455702391/4282912000:ℚ) (2941443293458,2957849784742)⟩,⟨powerIntervalFromScaled (129486500783998619/200000000000000000:ℚ) (5308623699618,5313415971298), powerIntervalFromScaled (698183542379196449/1000000000000000000:ℚ) (5925470669738,5929890879526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2441841875292,2457540248865)⟩,⟨powerIntervalFromScaled (139492691501538619/200000000000000000:ℚ) (5916570850111,5920997102278), powerIntervalFromScaled (749659118117496449/1000000000000000000:ℚ) (6572400544953,6576332292754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (564217633341240109/1000000000000000000:ℚ) (4344621797722,4349785705176), powerIntervalFromScaled (77622063665690071/125000000000000000:ℚ) (4995614859860,5000557570708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (2941443293458,2957849784742), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (87901429041115071/125000000000000000:ℚ) (5987729091834,5992106501627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2441841875292,2457540248865), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571)⟩,⟨powerIntervalFromScaled (702384811461140109/1000000000000000000:ℚ) (5977479358704,5981863878391), powerIntervalFromScaled (94146446768190071/125000000000000000:ℚ) (6617304189840,6621198560236)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3257025981647,3273675830171)⟩,⟨powerIntervalFromScaled (668703532527478621/1000000000000000000:ℚ) (5564570079834,5569219724744), powerIntervalFromScaled (21688032145202339/31250000000000000:ℚ) (5874033167714,5878488036306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571), powerIntervalFromScaled (57501384487/102789888000:ℚ) (2786130144090,2802361255786)⟩,⟨powerIntervalFromScaled (715834989965978621/1000000000000000000:ℚ) (6144937270725,6149202525616), powerIntervalFromScaled (2898999192931933/3906250000000000:ℚ) (6476646409162,6480656399274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3257025981647,3273675830171), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990)⟩,⟨powerIntervalFromScaled (669501505371684417/1000000000000000000:ℚ) (5574245079514,5578888999194), powerIntervalFromScaled (694359794820562577/1000000000000000000:ℚ) (5878259462216,5882711507221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57501384487/102789888000:ℚ) (2786130144090,2802361255786), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385)⟩,⟨powerIntervalFromScaled (715505989832184417/1000000000000000000:ℚ) (6140823864546,6145092127616), powerIntervalFromScaled (741449378576262577/1000000000000000000:ℚ) (6467820999569,6471838100076)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3477193312503,3493929673522)⟩,⟨powerIntervalFromScaled (66951397611571873/100000000000000000:ℚ) (5574396322513,5579040152505), powerIntervalFromScaled (173479934875752863/250000000000000000:ℚ) (5872833769727,5877289438848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064)⟩,⟨powerIntervalFromScaled (71431049046151873/100000000000000000:ℚ) (6125884107520,6130163263178), powerIntervalFromScaled (184972790085652863/250000000000000000:ℚ) (6448031134785,6452064117088)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3477193312503,3493929673522), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (334372683532156591/500000000000000000:ℚ) (5565077170639,5569726516070), powerIntervalFromScaled (69270171346633903/100000000000000000:ℚ) (5857824226599,5862289884207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064), powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777)⟩,⟨powerIntervalFromScaled (356126235748256591/500000000000000000:ℚ) (6100192470928,6104490236989), powerIntervalFromScaled (73747351125953903/100000000000000000:ℚ) (6417363886211,6421421308716)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4734930002546,4751047917170)⟩,⟨powerIntervalFromScaled (141073814272294511/250000000000000000:ℚ) (4345492480870,4350656180955), powerIntervalFromScaled (579558732468345037/1000000000000000000:ℚ) (4517756041512,4522873888198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (32495752511/51394944000:ℚ) (3647486077132,3664245648759)⟩,⟨powerIntervalFromScaled (168243870982569511/250000000000000000:ℚ) (5616426569573,5621045249279), powerIntervalFromScaled (686126134839145037/1000000000000000000:ℚ) (5777002758796,5781521256195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777), powerIntervalFromScaled (24562105483/41115955200:ℚ) (3219300058565,3235928413494)⟩,⟨powerIntervalFromScaled (178951801864194511/250000000000000000:ℚ) (6144589879601,6148855388695), powerIntervalFromScaled (729616380409345037/1000000000000000000:ℚ) (6318015445136,6322150605126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (731947955827,740698825250), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4734930002546,4751047917170), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (2244365971424731/4000000000000000:ℚ) (4309602284828,4314774326247), powerIntervalFromScaled (576240611725779907/1000000000000000000:ℚ) (4480129402118,4485258075629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/51394944000:ℚ) (3647486077132,3664245648759), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3705238403017,3721997552540)⟩,⟨powerIntervalFromScaled (2687849515685531/4000000000000000:ℚ) (5604115025090,5608741118380), powerIntervalFromScaled (684985004267179907/1000000000000000000:ℚ) (5763012829077,5767540310021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24562105483/41115955200:ℚ) (3219300058565,3235928413494), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899)⟩,⟨powerIntervalFromScaled (2856392797541931/4000000000000000:ℚ) (6123232369693,6127513453318), powerIntervalFromScaled (727803606123879907/1000000000000000000:ℚ) (6295163147436,6299315875333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (37/128:ℚ) (651901318950,660042563231)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (8740104197/12092928000:ℚ) (4895164771214,4911085140588)⟩,⟨powerIntervalFromScaled (278836294513004619/500000000000000000:ℚ) (4271405070123,4276585521235), powerIntervalFromScaled (11454147209630549/20000000000000000:ℚ) (4440171864938,4445311543033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3705238403017,3721997552540), powerIntervalFromScaled (10987164879/17131648000:ℚ) (3763485945691,3780240525239)⟩,⟨powerIntervalFromScaled (335378525280454619/500000000000000000:ℚ) (5589478564285,5594113421022), powerIntervalFromScaled (13673037997232549/20000000000000000:ℚ) (5746682829567,5751220735539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899), powerIntervalFromScaled (125041315541/205579776000:ℚ) (3349352990003,3366047102999)⟩,⟨powerIntervalFromScaled (356088196392454619/500000000000000000:ℚ) (6099243378084,6103541828697), powerIntervalFromScaled (14515564075758549/20000000000000000:ℚ) (6269661132298,6273833325625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (651901318950,660042563231), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (8740104197/12092928000:ℚ) (4895164771214,4911085140588), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (554039147061203361/1000000000000000000:ℚ) (4230928007811,4236116839407), powerIntervalFromScaled (142239906652890939/250000000000000000:ℚ) (4397911599787,4403062359186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/17131648000:ℚ) (3763485945691,3780240525239), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (669360137304303361/1000000000000000000:ℚ) (5572530682300,5577175618227), powerIntervalFromScaled (170531877290965939/250000000000000000:ℚ) (5728027461396,5732577196030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125041315541/205579776000:ℚ) (3349352990003,3366047102999), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116)⟩,⟨powerIntervalFromScaled (710042373575403361/1000000000000000000:ℚ) (6072640053903,6076957607042), powerIntervalFromScaled (180885201183165939/250000000000000000:ℚ) (6241527602873,6245721098873)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (35/128:ℚ) (576883030946,584412078960)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (6032502379/8223191040:ℚ) (5058312640742,5074007410849)⟩,⟨powerIntervalFromScaled (34386986514805551/62500000000000000:ℚ) (4188199774735,4193396854238), powerIntervalFromScaled (282499037618275263/500000000000000000:ℚ) (4353378277754,4358540088373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (33427236763/51394944000:ℚ) (3881469488331,3898202321497)⟩,⟨powerIntervalFromScaled (41735768323255551/62500000000000000:ℚ) (5553285958444,5557942250523), powerIntervalFromScaled (340206268347875263/500000000000000000:ℚ) (5707062514140,5711625438589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116), powerIntervalFromScaled (127272103667/205579776000:ℚ) (3482220235654,3498957816022)⟩,⟨powerIntervalFromScaled (44231046482474301/62500000000000000:ℚ) (6043440820756,6047779149359), powerIntervalFromScaled (360546028889425263/500000000000000000:ℚ) (6210782041160,6214998611148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (576883030946,584412078960), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (6032502379/8223191040:ℚ) (5058312640742,5074007410849), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5140981709726,5156552998834)⟩,⟨powerIntervalFromScaled (6826639179804497/12500000000000000:ℚ) (4143250571300,4148455657015), powerIntervalFromScaled (14020584738780857/25000000000000000:ℚ) (4306603088749,4311775807990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/51394944000:ℚ) (3881469488331,3898202321497), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3941206881908,3957922457712)⟩,⟨powerIntervalFromScaled (8324927356206997/12500000000000000:ℚ) (5531760059120,5536428940911), powerIntervalFromScaled (16962692619808357/25000000000000000:ℚ) (5683804869340,5688382297690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127272103667/205579776000:ℚ) (3482220235654,3498957816022), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3549712347791,3566463123079)⟩,⟨powerIntervalFromScaled (8814251524498247/12500000000000000:ℚ) (6011665383200,6016026091973), powerIntervalFromScaled (17960815751500857/25000000000000000:ℚ) (6177445214930,6181686558692)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5140981709726,5156552998834), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (1667057265006531/3125000000000000:ℚ) (4003951899540,4009177349930), powerIntervalFromScaled (560177503562315623/1000000000000000000:ℚ) (4299380432772,4304554772127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3941206881908,3957922457712), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (257013942783707/390625000000000:ℚ) (5434773145556,5439497265130), powerIntervalFromScaled (680154986344115623/1000000000000000000:ℚ) (5703916131754,5708481026252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3549712347791,3566463123079), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (4346763716693687/6250000000000000:ℚ) (5892105278191,5896548042519), powerIntervalFromScaled (719304439755815623/1000000000000000000:ℚ) (6188367446888,6192600702100)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5478983944463,5493988612731)⟩,⟨powerIntervalFromScaled (262065588532323787/500000000000000000:ℚ) (3902387589868,3907623549003), powerIntervalFromScaled (550494338653137787/1000000000000000000:ℚ) (4191554970535,4196751424765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4185143350288,4201746399370)⟩,⟨powerIntervalFromScaled (326677699200373787/500000000000000000:ℚ) (5379511688302,5384266181865), powerIntervalFromScaled (675128252064037787/1000000000000000000:ℚ) (5642615728355,5647218510138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3826766069906,3843511042960)⟩,⟨powerIntervalFromScaled (344589467020873787/500000000000000000:ℚ) (5814481414979,5818975608275), powerIntervalFromScaled (712663917197937787/1000000000000000000:ℚ) (6105326117178,6109620176846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5478983944463,5493988612731), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291)⟩,⟨powerIntervalFromScaled (513961378492114749/1000000000000000000:ℚ) (3792584563473,3797827643462), powerIntervalFromScaled (134993492551385907/250000000000000000:ℚ) (4075384931385,4080600786330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4185143350288,4201746399370), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (648005274008214749/1000000000000000000:ℚ) (5315465998439,5320254682169), powerIntervalFromScaled (167339507405760907/250000000000000000:ℚ) (5572505123302,5577150074375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3826766069906,3843511042960), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708)⟩,⟨powerIntervalFromScaled (682041914250414749/1000000000000000000:ℚ) (5726980521837,5731530917735), powerIntervalFromScaled (176298939415310907/250000000000000000:ℚ) (6012356302511,6016716527193)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (60632687092317291/125000000000000000:ℚ) (3485981057399,3491219601803), powerIntervalFromScaled (534084815865973797/1000000000000000000:ℚ) (4010803092657,4016027700953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (78628040220729791/125000000000000000:ℚ) (5090199002254,5095099121279), powerIntervalFromScaled (668313038858173797/1000000000000000000:ℚ) (5559837470533,5564489907266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554)⟩,⟨powerIntervalFromScaled (82404228506842291/125000000000000000:ℚ) (5450158248679,5454873769207), powerIntervalFromScaled (702368260070073797/1000000000000000000:ℚ) (5977274184998,5981658846751)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (52765858769598919/125000000000000000:ℚ) (2847163471055,2852264619723), powerIntervalFromScaled (64407114853132871/125000000000000000:ℚ) (3806517801144,3811760225773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (73381687981786419/125000000000000000:ℚ) (4603106853302,4608198491819), powerIntervalFromScaled (82432088959082871/125000000000000000:ℚ) (5452842528984,5457556542871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449)⟩,⟨powerIntervalFromScaled (76073105833536419/125000000000000000:ℚ) (4851071037261,4856073892809), powerIntervalFromScaled (86211445171195371/125000000000000000:ℚ) (5820782292710,5825272366184)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (308730477243862769/500000000000000000:ℚ) (4954472240525,4959432684914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (319511228716412769/500000000000000000:ℚ) (5208476353772,5213319694741)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (2257283386899/10000000000000:ℚ) (1143983904671,1147523474699), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (1653933910973/10000000000000:ℚ) (727238939978,729960113073), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (121936461063184377/1000000000000000000:ℚ) (466490696336,468532543962), powerIntervalFromScaled (357772088108821379/1000000000000000000:ℚ) (2237555349428,2242333985137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045)⟩,⟨powerIntervalFromScaled (22005255560584377/1000000000000000000:ℚ) (38520255934,38826597478), powerIntervalFromScaled (297181135224921379/1000000000000000000:ℚ) (1707621701252,1711927767155)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (27039766772798619/200000000000000000:ℚ) (542196786346,544453317306), powerIntervalFromScaled (38912152396715071/125000000000000000:ℚ) (1827041493423,1831472283788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11583214540018,11590990699045), powerIntervalFromScaled (1143864817/1027898880:ℚ) (12637734795562,12651251241746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30768212720801381/200000000000000000:ℚ) (654443861990,656991379265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (47821326580666113/250000000000000000:ℚ) (898839907279,901930870878), powerIntervalFromScaled (95843422211362687/250000000000000000:ℚ) (2474545830652,2479474889817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (19974517555737313/250000000000000000:ℚ) (252006247866,253331473380), powerIntervalFromScaled (58079722204708887/250000000000000000:ℚ) (1192958674142,1196578299953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1143864817/1027898880:ℚ) (12637734795562,12651251241746), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27762849227933887/250000000000000000:ℚ) (407089825200,408951033799)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (140024657551397831/500000000000000000:ℚ) (1566138564656,1570281362746), powerIntervalFromScaled (385202164603896209/1000000000000000000:ℚ) (2491755844391,2496694527612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783)⟩,⟨powerIntervalFromScaled (97275694902403791/1000000000000000000:ℚ) (335664851969,337292213546), powerIntervalFromScaled (90164754909802169/500000000000000000:ℚ) (824842971352,827780799415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (60539423039/51394944000:ℚ) (14313576328047,14337034722780)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60585681097296209/1000000000000000000:ℚ) (168412591310,169395477047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (306266552991594803/1000000000000000000:ℚ) (1784193037559,1788580396194), powerIntervalFromScaled (415796485774342527/1000000000000000000:ℚ) (2785183342330,2790260949168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (86309748275257473/1000000000000000000:ℚ) (281995663527,283433180961), powerIntervalFromScaled (173118487028205197/1000000000000000000:ℚ) (777239865546,780074217723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60539423039/51394944000:ℚ) (14313576328047,14337034722780), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84324697935642527/1000000000000000000:ℚ) (272598331499,274001176672)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (331199866589213803/1000000000000000000:ℚ) (1999646543676,2004238100091), powerIntervalFromScaled (111285580736685317/250000000000000000:ℚ) (3076069168975,3081240907075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594)⟩,⟨powerIntervalFromScaled (19254016970139683/250000000000000000:ℚ) (238875162376,240149646338), powerIntervalFromScaled (167605898651486197/1000000000000000000:ℚ) (741452782574,744206614544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14897455276274,14924595058450), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15494040666928,15525050568444)⟩,⟨powerIntervalFromScaled (1989901787713803/1000000000000000000:ℚ) (1162576212,1177681475), powerIntervalFromScaled (26697875426110317/250000000000000000:ℚ) (384544091429,386333584364)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (376556421520995751/1000000000000000000:ℚ) (2410711020130,2415602882203), powerIntervalFromScaled (17557139514627339/40000000000000000:ℚ) (3013722443547,3018877440239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107)⟩,⟨powerIntervalFromScaled (3736614608332661/40000000000000000:ℚ) (316438773976,317999649633), powerIntervalFromScaled (142085985740404249/1000000000000000000:ℚ) (582892332558,585257873343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15494040666928,15525050568444), powerIntervalFromScaled (126655816393/102789888000:ℚ) (15797111852897,15830128516217)⟩,⟨powerIntervalFromScaled (40571832306795751/1000000000000000000:ℚ) (93909764278,94536484842), powerIntervalFromScaled (3885174116107339/40000000000000000:ℚ) (334929546416,336554394774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (194264712716729513/500000000000000000:ℚ) (2523168486644,2528124300080), powerIntervalFromScaled (452148995302886741/1000000000000000000:ℚ) (3146848930583,3152037493411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (90486821628013259/1000000000000000000:ℚ) (302092734734,303602917087), powerIntervalFromScaled (70093852887220487/500000000000000000:ℚ) (571583599080,573919267393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126655816393/102789888000:ℚ) (15797111852897,15830128516217), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926)⟩,⟨powerIntervalFromScaled (24574647049679513/500000000000000000:ℚ) (124175693117,124954647627), powerIntervalFromScaled (106895734775186741/1000000000000000000:ℚ) (385090928943,386882183236)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (400170950605037611/1000000000000000000:ℚ) (2634040974696,2639052838979), powerIntervalFromScaled (232520840885247427/500000000000000000:ℚ) (3278398097182,3283611940204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731)⟩,⟨powerIntervalFromScaled (43996391666352573/500000000000000000:ℚ) (290041010304,291507855260), powerIntervalFromScaled (138725402283062389/1000000000000000000:ℚ) (562919639131,565232205306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926), powerIntervalFromScaled (128886604519/102789888000:ℚ) (16412838014497,16450013442199)⟩,⟨powerIntervalFromScaled (57389840587337611/1000000000000000000:ℚ) (155629892572,156555784105), powerIntervalFromScaled (58164261357047427/500000000000000000:ℚ) (435570955703,437520219120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (205739203228061281/500000000000000000:ℚ) (2743151612456,2748212138285), powerIntervalFromScaled (238801865960971373/500000000000000000:ℚ) (3408185996848,3413417406049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (42968123569228627/500000000000000000:ℚ) (280219874195,281650874483), powerIntervalFromScaled (68850918096288719/500000000000000000:ℚ) (556879879253,559176228099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128886604519/102789888000:ℚ) (16412838014497,16450013442199), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070)⟩,⟨powerIntervalFromScaled (32645459006661281/500000000000000000:ℚ) (187797435994,188864133681), powerIntervalFromScaled (62712469835771373/500000000000000000:ℚ) (486056831911,488155740931)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343)⟩,⟨powerIntervalFromScaled (434385958711053307/1000000000000000000:ℚ) (2968398836331,2973540510815), powerIntervalFromScaled (47215143887308327/100000000000000000:ℚ) (3351660346958,3356884987605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500)⟩,⟨powerIntervalFromScaled (9668142821121673/100000000000000000:ℚ) (332682062193,334299214487), powerIntervalFromScaled (125183010958146693/1000000000000000000:ℚ) (484691790676,486786755839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16725503599501,16764831758070), powerIntervalFromScaled (261119391227/205579776000:ℚ) (16883039320536,16923462340006)⟩,⟨powerIntervalFromScaled (84786728371553307/1000000000000000000:ℚ) (274776682997,276187606062), powerIntervalFromScaled (11823769133938327/100000000000000000:ℚ) (446022561692,448003461030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (439910702766008739/1000000000000000000:ℚ) (3023550877100,3028708634026), powerIntervalFromScaled (478056899267513289/1000000000000000000:ℚ) (3412897449235,3418129361973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829)⟩,⟨powerIntervalFromScaled (96095639787386711/1000000000000000000:ℚ) (329750009077,331357088479), powerIntervalFromScaled (124891996939991261/1000000000000000000:ℚ) (483051389447,485141607916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261119391227/205579776000:ℚ) (16883039320536,16923462340006), powerIntervalFromScaled (26223478529/20557977600:ℚ) (17041377864956,17082908135602)⟩,⟨powerIntervalFromScaled (88603601362308739/1000000000000000000:ℚ) (292978373567,294455846021), powerIntervalFromScaled (122406776889913289/1000000000000000000:ℚ) (469113873178,471163437885)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645)⟩,⟨powerIntervalFromScaled (445350736498806387/1000000000000000000:ℚ) (3078167220501,3083339490441), powerIntervalFromScaled (483877942644332937/1000000000000000000:ℚ) (3473598202339,3478835778015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479)⟩,⟨powerIntervalFromScaled (95621074672267063/1000000000000000000:ℚ) (327380637753,328979550105), powerIntervalFromScaled (124711965481693613/1000000000000000000:ℚ) (482037453075,484124733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (17041377864956,17082908135602), powerIntervalFromScaled (263350179353/205579776000:ℚ) (17200519883211,17243169840123)⟩,⟨powerIntervalFromScaled (92334436519906387/1000000000000000000:ℚ) (311119360892,312661550613), powerIntervalFromScaled (126490030492132937/1000000000000000000:ℚ) (492080711180,494196959086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (450705754830782697/1000000000000000000:ℚ) (3132228411314,3137413686405), powerIntervalFromScaled (489614241595631223/1000000000000000000:ℚ) (3533742362205,3538984057887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (95258082544268777/1000000000000000000:ℚ) (325571938668,327164600074), powerIntervalFromScaled (124643242488817303/1000000000000000000:ℚ) (481650581658,483736740425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263350179353/205579776000:ℚ) (17200519883211,17243169840123), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476)⟩,⟨powerIntervalFromScaled (95978933149482697/1000000000000000000:ℚ) (329166828843,330771900331), powerIntervalFromScaled (130487129334531223/1000000000000000000:ℚ) (514893371661,517074338016)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638)⟩,⟨powerIntervalFromScaled (91195091176342051/200000000000000000:ℚ) (3185715407035,3190912240262), powerIntervalFromScaled (495265472142969573/1000000000000000000:ℚ) (3593310086602,3598554424869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419)⟩,⟨powerIntervalFromScaled (95007009578930427/1000000000000000000:ℚ) (324322744047,325911079796), powerIntervalFromScaled (24937230119837949/200000000000000000:ℚ) (481892118530,483978977714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476), powerIntervalFromScaled (265580967479/205579776000:ℚ) (17521216931857,17566143745218)⟩,⟨powerIntervalFromScaled (19907358744462051/200000000000000000:ℚ) (347089865819,348755984443), powerIntervalFromScaled (134397754000969573/1000000000000000000:ℚ) (537523548997,539767288522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (92231908180261309/200000000000000000:ℚ) (3238609567806,3243816572258), powerIntervalFromScaled (500831313664692597/1000000000000000000:ℚ) (3652281925673,3657527493884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366)⟩,⟨powerIntervalFromScaled (94868198522407403/1000000000000000000:ℚ) (323632746650,325218690158), powerIntervalFromScaled (24968201850218691/200000000000000000:ℚ) (482764159223,484853545740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265580967479/205579776000:ℚ) (17521216931857,17566143745218), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17682773252031,17728857324585)⟩,⟨powerIntervalFromScaled (20601544761541309/200000000000000000:ℚ) (364859284944,366584620456), powerIntervalFromScaled (138221588399492597/1000000000000000000:ℚ) (559944230494,562248819047)⟩⟩])

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843)⟩,⟨powerIntervalFromScaled (466257714203098087/1000000000000000000:ℚ) (3290892646957,3296108495069), powerIntervalFromScaled (506311448824804853/1000000000000000000:ℚ) (3710638813027,3715884262573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965)⟩,⟨powerIntervalFromScaled (94841988762995147/1000000000000000000:ℚ) (323502515759,325088007517), powerIntervalFromScaled (125108134750701913/1000000000000000000:ℚ) (484269558466,486363302610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17682773252031,17728857324585), powerIntervalFromScaled (53562351121/41115955200:ℚ) (17845135625638,17892389570503)⟩,⟨powerIntervalFromScaled (106391432007598087/1000000000000000000:ℚ) (382447471037,384230200464), powerIntervalFromScaled (141958319690804853/1000000000000000000:ℚ) (582129604063,584493139997)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21551023553481,21626716441659)⟩,⟨powerIntervalFromScaled (477760739210359039/1000000000000000000:ℚ) (3409818126106,3415049710791), powerIntervalFromScaled (502605165725228529/1000000000000000000:ℚ) (3671139577061,3676385251211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965), powerIntervalFromScaled (25154170493/20557977600:ℚ) (15556390973862,15587811514053)⟩,⟨powerIntervalFromScaled (101285327035371471/1000000000000000000:ℚ) (356006718832,357702711543), powerIntervalFromScaled (118996784226040961/1000000000000000000:ℚ) (450199689344,452193134043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53562351121/41115955200:ℚ) (17845135625638,17892389570503), powerIntervalFromScaled (536738905273/411159552000:ℚ) (17926619282387,17974462907143)⟩,⟨powerIntervalFromScaled (116178686001959039/1000000000000000000:ℚ) (434753978874,436700754394), powerIntervalFromScaled (137379812273628529/1000000000000000000:ℚ) (554983939833,557275178648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21551023553481,21626716441659), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2401382113387019/5000000000000000:ℚ) (3436002645888,3441236894053), powerIntervalFromScaled (252624510165592277/500000000000000000:ℚ) (3699302573277,3704548148865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25154170493/20557977600:ℚ) (15556390973862,15587811514053), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (50692629786557723/500000000000000000:ℚ) (356518474835,358216172313), powerIntervalFromScaled (595934176422481/5000000000000000:ℚ) (451247409049,453243991704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536738905273/411159552000:ℚ) (17926619282387,17974462907143), powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605)⟩,⟨powerIntervalFromScaled (589179977840019/5000000000000000:ℚ) (443817059394,445791312324), powerIntervalFromScaled (69575547523592277/500000000000000000:ℚ) (565437531912,567756831466)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21731773425147,21808932874769)⟩,⟨powerIntervalFromScaled (19310819600366001/40000000000000000:ℚ) (3462024071234,3467260684576), powerIntervalFromScaled (507871245501165429/1000000000000000000:ℚ) (3727301716585,3732546891330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (126236594591/102789888000:ℚ) (15682828081625,15715084857214)⟩,⟨powerIntervalFromScaled (101513556254334571/1000000000000000000:ℚ) (357175821765,358875707465), powerIntervalFromScaled (4776204162985999/40000000000000000:ℚ) (452451629856,454451814898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605), powerIntervalFromScaled (538969693399/411159552000:ℚ) (18090191934408,18139224433989)⟩,⟨powerIntervalFromScaled (4778854564134001/40000000000000000:ℚ) (452817395126,454818673436), powerIntervalFromScaled (140900401423165429/1000000000000000000:ℚ) (575821236905,578168136221)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21731773425147,21808932874769), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (60655363155844853/125000000000000000:ℚ) (3487880252228,3493118939659), powerIntervalFromScaled (255235901428811743/500000000000000000:ℚ) (3755134771862,3760379251106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126236594591/102789888000:ℚ) (15682828081625,15715084857214), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617)⟩,⟨powerIntervalFromScaled (50835129094288257/500000000000000000:ℚ) (357979221947,359681779711), powerIntervalFromScaled (14956453638180147/125000000000000000:ℚ) (453812953680,455817205564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (538969693399/411159552000:ℚ) (18090191934408,18139224433989), powerIntervalFromScaled (270042543731/205579776000:ℚ) (18172281088733,18221912794253)⟩,⟨powerIntervalFromScaled (15135594521607353/125000000000000000:ℚ) (461752084845,463779938513), powerIntervalFromScaled (71313846787511743/500000000000000000:ℚ) (586132193619,588506234594)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21913343898821,21991983535702)⟩,⟨powerIntervalFromScaled (487693632609694303/1000000000000000000:ℚ) (3513569061454,3518809539046), powerIntervalFromScaled (513050654212090953/1000000000000000000:ℚ) (3782799526271,3788043022925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617), powerIntervalFromScaled (42234112239/34263296000:ℚ) (15809821523749,15842922930662)⟩,⟨powerIntervalFromScaled (101855406291909047/1000000000000000000:ℚ) (358929192619,360634906608), powerIntervalFromScaled (119926448703005697/1000000000000000000:ℚ) (455332031859,457340814973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (270042543731/205579776000:ℚ) (18172281088733,18221912794253), powerIntervalFromScaled (21648019261/16446382080:ℚ) (18254572234413,18304806332214)⟩,⟨powerIntervalFromScaled (122676136517594303/1000000000000000000:ℚ) (470618296076,472672277154), powerIntervalFromScaled (144332933863290953/1000000000000000000:ℚ) (596367602109,598768329559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21913343898821,21991983535702), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (61265329561733523/125000000000000000:ℚ) (3539088393771,3544330384708), powerIntervalFromScaled (515607761562837343/1000000000000000000:ℚ) (3810293789042,3815536023538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42234112239/34263296000:ℚ) (15809821523749,15842922930662), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321)⟩,⟨powerIntervalFromScaled (102069041289262657/1000000000000000000:ℚ) (360026305982,361735660597), powerIntervalFromScaled (15028700126666477/125000000000000000:ℚ) (457009565109,459023343691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21648019261/16446382080:ℚ) (18254572234413,18304806332214), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549)⟩,⟨powerIntervalFromScaled (15530683756633523/125000000000000000:ℚ) (479413262836,481492925514), powerIntervalFromScaled (146016084833537343/1000000000000000000:ℚ) (606524721886,608951683578)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (590512181267/411159552000:ℚ) (22095735567075,22175869058587)⟩,⟨powerIntervalFromScaled (123132470367305683/250000000000000000:ℚ) (3564436166093,3569679400618), powerIntervalFromScaled (518143087093426843/1000000000000000000:ℚ) (3837615391265,3842856091504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321), powerIntervalFromScaled (127168078843/102789888000:ℚ) (15937371689640,15971326150492)⟩,⟨powerIntervalFromScaled (102311203716073157/1000000000000000000:ℚ) (361271189190,362984668999), powerIntervalFromScaled (30140281000944317/250000000000000000:ℚ) (458846303442,460865541492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18337065450643,18387905132549), powerIntervalFromScaled (543431269651/411159552000:ℚ) (18419760816483,18471209279797)⟩,⟨powerIntervalFromScaled (31448180466855683/250000000000000000:ℚ) (488134283525,490239184182), powerIntervalFromScaled (147677109214426843/1000000000000000000:ℚ) (616600870213,619053616894)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (22095735567075,22175869058587), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (61864416534873787/125000000000000000:ℚ) (3589610317189,3594854532551), powerIntervalFromScaled (130164148292609887/250000000000000000:ℚ) (3864762185685,3870001086982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127168078843/102789888000:ℚ) (15937371689640,15971326150492), powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996)⟩,⟨powerIntervalFromScaled (25645483480040113/250000000000000000:ℚ) (362664524311,364382613968), powerIntervalFromScaled (15115131933063713/125000000000000000:ℚ) (460843046056,462868207248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543431269651/411159552000:ℚ) (18419760816483,18471209279797), powerIntervalFromScaled (272273331857/205579776000:ℚ) (18502658410863,18554718858357)⟩,⟨powerIntervalFromScaled (15914732152473787/125000000000000000:ℚ) (496778718938,498908416188), powerIntervalFromScaled (37328992478984887/250000000000000000:ℚ) (626593420506,629071505924)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (592742969393/411159552000:ℚ) (22278949020664,22360590075634)⟩,⟨powerIntervalFromScaled (497278953837337929/1000000000000000000:ℚ) (3614608807470,3619853747874), powerIntervalFromScaled (130787060585513597/250000000000000000:ℚ) (3891732046505,3896968891542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996), powerIntervalFromScaled (127633820969/102789888000:ℚ) (16065478967545,16100294931578)⟩,⟨powerIntervalFromScaled (25720318015886403/250000000000000000:ℚ) (364207048233,365930232405), powerIntervalFromScaled (121309433010762071/1000000000000000000:ℚ) (463000641194,465032188784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (272273331857/205579776000:ℚ) (18502658410863,18554718858357), powerIntervalFromScaled (545662057777/411159552000:ℚ) (18585758312582,18638433952489)⟩,⟨powerIntervalFromScaled (128820841538537929/1000000000000000000:ℚ) (505343990392,507498045126), powerIntervalFromScaled (37733157506888597/250000000000000000:ℚ) (636499800815,639002781740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (22278949020664,22360590075634), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (124905177806890771/250000000000000000:ℚ) (3639429618798,3644675035348), powerIntervalFromScaled (262808998667959643/500000000000000000:ℚ) (3918522869192,3923757407963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127633820969/102789888000:ℚ) (16065478967545,16100294931578), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (51604629062240357/500000000000000000:ℚ) (365899552539,367628315824), powerIntervalFromScaled (30431573521084229/250000000000000000:ℚ) (465319985972,467358382709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545662057777/411159552000:ℚ) (18585758312582,18638433952489), powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316)⟩,⟨powerIntervalFromScaled (32575410104840771/250000000000000000:ℚ) (513827577968,516005553386), powerIntervalFromScaled (76263526408209643/500000000000000000:ℚ) (646317492392,648844928629)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22462984848540,22546147217144)⟩,⟨powerIntervalFromScaled (125485142425266481/250000000000000000:ℚ) (3664070754291,3669316404941), powerIntervalFromScaled (66008227632221549/125000000000000000:ℚ) (3945132570295,3950364560052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (8539970873/6852659200:ℚ) (16194143744564,16229829687577)⟩,⟨powerIntervalFromScaled (12945741487365951/125000000000000000:ℚ) (367742883333,369477710179), powerIntervalFromScaled (30542918988758519/250000000000000000:ℚ) (467802026168,469847734202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316), powerIntervalFromScaled (547892845903/411159552000:ℚ) (18752565352580,18806481023824)⟩,⟨powerIntervalFromScaled (32940054906041481/250000000000000000:ℚ) (522227018855,524428480497), powerIntervalFromScaled (19262400215721549/125000000000000000:ℚ) (656044028336,658595482733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22462984848540,22546147217144), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (504238494674881173/1000000000000000000:ℚ) (3688530238136,3693775887631), powerIntervalFromScaled (530491676589112241/1000000000000000000:ℚ) (3971559087256,3976788292456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8539970873/6852659200:ℚ) (16194143744564,16229829687577), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108)⟩,⟨powerIntervalFromScaled (103951333002487759/1000000000000000000:ℚ) (369737941029,371479315653), powerIntervalFromScaled (122645615722718827/1000000000000000000:ℚ) (470447755999,472501236786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (547892845903/411159552000:ℚ) (18752565352580,18806481023824), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18836272647805,18890813168859)⟩,⟨powerIntervalFromScaled (133196545078881173/1000000000000000000:ℚ) (530539905780,532764421547), powerIntervalFromScaled (155649040372612241/1000000000000000000:ℚ) (665676992303,668252030760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22647843637861,22732541111525)⟩,⟨powerIntervalFromScaled (101302890346172639/200000000000000000:ℚ) (3712806115412,3718051535237), powerIntervalFromScaled (21315821087445781/40000000000000000:ℚ) (3997800378240,4003026570496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108), powerIntervalFromScaled (7562665013/6046464000:ℚ) (16323366406651,16359930830944)⟩,⟨powerIntervalFromScaled (4174620034878219/40000000000000000:ℚ) (371885680101,373634086403), powerIntervalFromScaled (24629630063747361/200000000000000000:ℚ) (473258217853,475319932064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18836272647805,18890813168859), powerIntervalFromScaled (550123634029/411159552000:ℚ) (18920182564262,18975351165134)⟩,⟨powerIntervalFromScaled (26922116574432639/200000000000000000:ℚ) (538763885539,541011025711), powerIntervalFromScaled (6287061301881781/40000000000000000:ℚ) (675214017295,677812208763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22647843637861,22732541111525), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (508768406613543383/1000000000000000000:ℚ) (3736896451910,3742141420235), powerIntervalFromScaled (535277336277526713/1000000000000000000:ℚ) (4023854421962,4029077379981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562665013/6046464000:ℚ) (16323366406651,16359930830944), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454)⟩,⟨powerIntervalFromScaled (104808474767473287/1000000000000000000:ℚ) (374187108795,375943030277), powerIntervalFromScaled (123679316507456617/1000000000000000000:ℚ) (476234502003,478304909423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550123634029/411159552000:ℚ) (18920182564262,18975351165134), powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225)⟩,⟨powerIntervalFromScaled (136002299253643383/1000000000000000000:ℚ) (546896657593,549165994845), powerIntervalFromScaled (158681642209626713/1000000000000000000:ℚ) (684652784501,687273700980)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22833525974002,22919772385300)⟩,⟨powerIntervalFromScaled (255500162614232081/500000000000000000:ℚ) (3760799333960,3766043635585), powerIntervalFromScaled (537637067462914823/1000000000000000000:ℚ) (4049719217518,4054938727052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454), powerIntervalFromScaled (129031047347/102789888000:ℚ) (16453147338628,16490598772934)⟩,⟨powerIntervalFromScaled (105280293773685177/1000000000000000000:ℚ) (376643288803,378407208476), powerIntervalFromScaled (62119575444067919/500000000000000000:ℚ) (479377746292,481457305727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (19004295180102,19060095096225), powerIntervalFromScaled (110470884431/82231910400:ℚ) (19088610573348,19145045045572)⟩,⟨powerIntervalFromScaled (68685830316232081/500000000000000000:ℚ) (554935972758,557227082170), powerIntervalFromScaled (160164333490114823/1000000000000000000:ℚ) (693991022201,696634238738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22833525974002,22919772385300), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739)⟩,⟨powerIntervalFromScaled (513210173641325761/1000000000000000000:ℚ) (3784512868274,3789756294573), powerIntervalFromScaled (539974684511771887/1000000000000000000:ℚ) (4075392784229,4080608638021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129031047347/102789888000:ℚ) (16453147338628,16490598772934), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603)⟩,⟨powerIntervalFromScaled (105780996801828113/1000000000000000000:ℚ) (379255334902,381027735203), powerIntervalFromScaled (124827689896074239/1000000000000000000:ℚ) (482689135790,484778304964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110470884431/82231910400:ℚ) (19088610573348,19145045045572), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19173128821893,19230201096481)⟩,⟨powerIntervalFromScaled (138718633575925761/1000000000000000000:ℚ) (562879631958,565192091015), powerIntervalFromScaled (161624570685971887/1000000000000000000:ℚ) (703226504730,705891599409)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739), powerIntervalFromScaled (601666121897/411159552000:ℚ) (23020032440575,23107841663126)⟩,⟨powerIntervalFromScaled (515397918075756371/1000000000000000000:ℚ) (3808035181778,3813277530643), powerIntervalFromScaled (271145075680325439/500000000000000000:ℚ) (4100873161475,4106085159199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603), powerIntervalFromScaled (43165596491/34263296000:ℚ) (16583486924187,16621833923611)⟩,⟨powerIntervalFromScaled (53155311295424561/500000000000000000:ℚ) (382024414558,383805777253), powerIntervalFromScaled (125444969804843629/1000000000000000000:ℚ) (486169902432,488269137888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19173128821893,19230201096481), powerIntervalFromScaled (554585210281/411159552000:ℚ) (19257850003504,19315563332122)⟩,⟨powerIntervalFromScaled (140043184807256371/1000000000000000000:ℚ) (570725485040,573058873640), powerIntervalFromScaled (81531159130125439/500000000000000000:ℚ) (712357051488,715043605417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (23020032440575,23107841663126), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (64695440614012153/125000000000000000:ℚ) (3831364421454,3836605497242), powerIntervalFromScaled (544583432112854251/1000000000000000000:ℚ) (4126158408553,4131366356763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43165596491/34263296000:ℚ) (16583486924187,16621833923611), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (106869209709645749/1000000000000000000:ℚ) (384951747498,386742553595), powerIntervalFromScaled (15761378340837847/125000000000000000:ℚ) (489821324621,491931081621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554585210281/411159552000:ℚ) (19257850003504,19315563332122), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532)⟩,⟨powerIntervalFromScaled (17668160150624653/125000000000000000:ℚ) (578471429664,580825330113), powerIntervalFromScaled (164477540840654251/1000000000000000000:ℚ) (721380526001,724088123301)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (603896910023/411159552000:ℚ) (23207363619430,23296749567800)⟩,⟨powerIntervalFromScaled (6496337008572319/12500000000000000:ℚ) (3854498754194,3859738367665), powerIntervalFromScaled (546854491036004101/1000000000000000000:ℚ) (4151246604521,4156450316592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (129962531599/102789888000:ℚ) (16714385545902,16753636691859)⟩,⟨powerIntervalFromScaled (107456796558095899/1000000000000000000:ℚ) (388038605249,389839334900), powerIntervalFromScaled (1584573707692681/12500000000000000:ℚ) (493644726827,495765459246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532), powerIntervalFromScaled (556815998407/411159552000:ℚ) (19427901476361,19486906689615)⟩,⟨powerIntervalFromScaled (1782811122514819/12500000000000000:ℚ) (586115410243,588489407251), powerIntervalFromScaled (165870203217504101/1000000000000000000:ℚ) (730294835033,733023062818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (23207363619430,23296749567800), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325)⟩,⟨powerIntervalFromScaled (52182819208618843/100000000000000000:ℚ) (3877436366648,3882674334914), powerIntervalFromScaled (109820658512137787/200000000000000000:ℚ) (4176135848054,4181335144129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129962531599/102789888000:ℚ) (16714385545902,16753636691859), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026)⟩,⟨powerIntervalFromScaled (21614684273842213/200000000000000000:ℚ) (391286310652,393097443057), powerIntervalFromScaled (12746961526661157/100000000000000000:ℚ) (497641479144,499773639365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (556815998407/411159552000:ℚ) (19427901476361,19486906689615), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19513231922509,19572887977141)⟩,⟨powerIntervalFromScaled (14388197777928843/100000000000000000:ℚ) (593655416940,596049097609), powerIntervalFromScaled (33448054068457787/200000000000000000:ℚ) (739097927733,741846376096)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325), powerIntervalFromScaled (606127698149/411159552000:ℚ) (23395520090675,23486496720276)⟩,⟨powerIntervalFromScaled (32745449122187559/62500000000000000:ℚ) (3900175465083,3905411611548), powerIntervalFromScaled (22053192051167907/40000000000000000:ℚ) (4200824257310,4206018964240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026), powerIntervalFromScaled (5217130949/4111595520:ℚ) (16845843585232,16886007485385)⟩,⟨powerIntervalFromScaled (4348764888396093/40000000000000000:ℚ) (394696237338,396518250646), powerIntervalFromScaled (8012638644987441/62500000000000000:ℚ) (501812996842,503957035650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19513231922509,19572887977141), powerIntervalFromScaled (559046786533/411159552000:ℚ) (19598765611528,19659075780749)⟩,⟨powerIntervalFromScaled (9069782029650059/62500000000000000:ℚ) (601089484723,603502438540), powerIntervalFromScaled (6743508293059907/40000000000000000:ℚ) (747787794837,750556056821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (23395520090675,23486496720276), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (65750488660544023/125000000000000000:ℚ) (3922714275239,3927948429542), powerIntervalFromScaled (110706796388740517/200000000000000000:ℚ) (4225309969786,4230499921077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5217130949/4111595520:ℚ) (16845843585232,16886007485385), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717)⟩,⟨powerIntervalFromScaled (21878787396659483/200000000000000000:ℚ) (398269809189,400103180399), powerIntervalFromScaled (16120467657493477/125000000000000000:ℚ) (506160739894,508317106369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559046786533/411159552000:ℚ) (19598765611528,19659075780749), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943)⟩,⟨powerIntervalFromScaled (18291057671206523/125000000000000000:ℚ) (608415692457,610847511276), powerIntervalFromScaled (33982495887860517/200000000000000000:ℚ) (756362467889,759150139469)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23584502432685,23677083739675)⟩,⟨powerIntervalFromScaled (528058329216267097/1000000000000000000:ℚ) (3945051042202,3950283040160), powerIntervalFromScaled (555715799464731581/1000000000000000000:ℚ) (4249591142189,4254776177941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717), powerIntervalFromScaled (43631338617/34263296000:ℚ) (16977861422532,17018946710731)⟩,⟨powerIntervalFromScaled (110097903429668419/1000000000000000000:ℚ) (402008499763,403853704619), powerIntervalFromScaled (129754219418332903/1000000000000000000:ℚ) (510686212484,512855353887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943), powerIntervalFromScaled (561277574659/411159552000:ℚ) (19770443026603,19832071266098)⟩,⟨powerIntervalFromScaled (147517792096467097/1000000000000000000:ℚ) (615632162055,618082440081), powerIntervalFromScaled (171214552107031581/1000000000000000000:ℚ) (764820018523,767626698577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23584502432685,23677083739675), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449)⟩,⟨powerIntervalFromScaled (530090413040736613/1000000000000000000:ℚ) (3967184030264,3972413713813), powerIntervalFromScaled (557875218910263927/1000000000000000000:ℚ) (4273665950314,4278845917165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43631338617/34263296000:ℚ) (16977861422532,17018946710731), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063)⟩,⟨powerIntervalFromScaled (110831059128336073/1000000000000000000:ℚ) (405913831707,407771344594), powerIntervalFromScaled (130573687974563387/1000000000000000000:ℚ) (515390962502,517573324167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561277574659/411159552000:ℚ) (19770443026603,19832071266098), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19856586906562,19918879112458)⟩,⟨powerIntervalFromScaled (148684472432536613/1000000000000000000:ℚ) (622737057665,625205391437), powerIntervalFromScaled (172493890911163927/1000000000000000000:ℚ) (773158557759,775983848040)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23774311222112,23868511243299)⟩,⟨powerIntervalFromScaled (133025032048600681/250000000000000000:ℚ) (3989111522801,3994338739940), powerIntervalFromScaled (112002441100700509/200000000000000000:ℚ) (4297532588907,4302707339977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063), powerIntervalFromScaled (131359757977/102789888000:ℚ) (17110439437058,17152454773277)⟩,⟨powerIntervalFromScaled (22318688299739491/200000000000000000:ℚ) (409987376134,411857669969), powerIntervalFromScaled (32855545489299319/250000000000000000:ℚ) (520276581016,522472606235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19856586906562,19918879112458), powerIntervalFromScaled (112701672557/82231910400:ℚ) (19942934337196,20005893804135)⟩,⟨powerIntervalFromScaled (37457117575225681/250000000000000000:ℚ) (629728584904,632214573267), powerIntervalFromScaled (34750092317420509/200000000000000000:ℚ) (781376235349,784219740454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23774311222112,23868511243299), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (534087442259341411/1000000000000000000:ℚ) (4010831822148,4016056426878), powerIntervalFromScaled (562126724622169711/1000000000000000000:ℚ) (4321189271555,4326358666384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131359757977/102789888000:ℚ) (17110439437058,17152454773277), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (112385087801830289/1000000000000000000:ℚ) (414230751993,416114298118), powerIntervalFromScaled (132299736246058589/1000000000000000000:ℚ) (525344701743,527554831652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112701672557/82231910400:ℚ) (19942934337196,20005893804135), powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110)⟩,⟨powerIntervalFromScaled (150949753767741411/1000000000000000000:ℚ) (636604990118,639108234205), powerIntervalFromScaled (174984230022469711/1000000000000000000:ℚ) (789471239139,792332566479)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23964947033898,24060779846640)⟩,⟨powerIntervalFromScaled (536052322961473261/1000000000000000000:ℚ) (4032343249475,4037565101740), powerIntervalFromScaled (282109370898170529/500000000000000000:ℚ) (4344634230557,4349798135052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (131825500103/102789888000:ℚ) (17243578006975,17286532077253)⟩,⟨powerIntervalFromScaled (56603017571179471/500000000000000000:ℚ) (418645625414,420542893484), powerIntervalFromScaled (133206385572726739/1000000000000000000:ℚ) (530597000492,532821673953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110), powerIntervalFromScaled (33278773583/24185856000:ℚ) (20116240156936,20180544051237)⟩,⟨powerIntervalFromScaled (152048291042073261/1000000000000000000:ℚ) (643364559702,645884662901), powerIntervalFromScaled (88097581128020529/500000000000000000:ℚ) (797441794477,800320554241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23964947033898,24060779846640), powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554)⟩,⟨powerIntervalFromScaled (134498684542467983/250000000000000000:ℚ) (4053644144677,4058863110308), powerIntervalFromScaled (283144111353858943/500000000000000000:ℚ) (4367865716822,4373024003193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131825500103/102789888000:ℚ) (17243578006975,17286532077253), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784)⟩,⟨powerIntervalFromScaled (57028160234641057/500000000000000000:ℚ) (423233709038,425145166904), powerIntervalFromScaled (33535541130607017/250000000000000000:ℚ) (536035194604,538274848088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33278773583/24185856000:ℚ) (20116240156936,20180544051237), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20203198698956,20268179770240)⟩,⟨powerIntervalFromScaled (38281012618417983/250000000000000000:ℚ) (650005619429,652542187360), powerIntervalFromScaled (88691612238158943/500000000000000000:ℚ) (805286163635,808181968755)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (532228525395374201/1000000000000000000:ℚ) (3990513719252,3995740772819), powerIntervalFromScaled (115604446481632233/200000000000000000:ℚ) (4500320261029,4505443180477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330)⟩,⟨powerIntervalFromScaled (21636451783647767/200000000000000000:ℚ) (391860428304,393673395653), powerIntervalFromScaled (142793238034325799/1000000000000000000:ℚ) (587123408881,589500045318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20203198698956,20268179770240), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119)⟩,⟨powerIntervalFromScaled (146490870052874201/1000000000000000000:ℚ) (609399561801,611833904452), powerIntervalFromScaled (37470679512132233/200000000000000000:ℚ) (872054384797,875090959913)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249)⟩,⟨powerIntervalFromScaled (107182834396379523/200000000000000000:ℚ) (4030829600076,4036051651376), powerIntervalFromScaled (145522586325497793/250000000000000000:ℚ) (4546530141104,4551639406808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883)⟩,⟨powerIntervalFromScaled (27500333133652207/250000000000000000:ℚ) (401494974259,403338556667), powerIntervalFromScaled (28979464488360477/200000000000000000:ℚ) (599767459217,602176995273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20553072193049,20620795184966)⟩,⟨powerIntervalFromScaled (29688329529699523/200000000000000000:ℚ) (621256188598,623720768618), powerIntervalFromScaled (47414086218422793/250000000000000000:ℚ) (887712048741,890780557388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (539509294017195951/1000000000000000000:ℚ) (4070277442291,4075494042901), powerIntervalFromScaled (73258475073036717/125000000000000000:ℚ) (4591853043565,4596948267659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (13992290377975783/125000000000000000:ℚ) (411834323290,413710392918), powerIntervalFromScaled (147118627024104049/1000000000000000000:ℚ) (613207185834,615651274498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20553072193049,20620795184966), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962)⟩,⟨powerIntervalFromScaled (150300658927395951/1000000000000000000:ℚ) (632621484417,635114745255), powerIntervalFromScaled (23983413700336717/125000000000000000:ℚ) (902826245563,905925205230)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680)⟩,⟨powerIntervalFromScaled (543013641707819909/1000000000000000000:ℚ) (4108844957212,4114055702137), powerIntervalFromScaled (147488582521525219/250000000000000000:ℚ) (4636275739907,4641356582865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905)⟩,⟨powerIntervalFromScaled (28498379847849781/250000000000000000:ℚ) (422894302694,424804713306), powerIntervalFromScaled (149457421039280091/1000000000000000000:ℚ) (627458241940,629938509584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262)⟩,⟨powerIntervalFromScaled (152067657873319909/1000000000000000000:ℚ) (643483929197,646004329202), powerIntervalFromScaled (48496506886075219/250000000000000000:ℚ) (917384666397,920512615679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680), powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713)⟩,⟨powerIntervalFromScaled (17075842730816393/31250000000000000:ℚ) (4146520145167,4151724671854), powerIntervalFromScaled (118749933582872781/200000000000000000:ℚ) (4679785285556,4684851455220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527)⟩,⟨powerIntervalFromScaled (23233441660847219/200000000000000000:ℚ) (434691417157,436638002071), powerIntervalFromScaled (1186827902809183/7812500000000000:ℚ) (642536858563,645054902856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010)⟩,⟨powerIntervalFromScaled (1201112504453317/7812500000000000:ℚ) (653832585691,656378597480), powerIntervalFromScaled (39202447348812781/200000000000000000:ℚ) (931375525236,934531023076)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900)⟩,⟨powerIntervalFromScaled (549749025473591811/1000000000000000000:ℚ) (4183291292648,4188489279996), powerIntervalFromScaled (597453550411843821/1000000000000000000:ℚ) (4722369017072,4727420267674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527), powerIntervalFromScaled (67426411961/51394944000:ℚ) (18122668189398,18171937543479)⟩,⟨powerIntervalFromScaled (118459674130256179/1000000000000000000:ℚ) (447242822923,449227392885), powerIntervalFromScaled (154488543508508189/1000000000000000000:ℚ) (658459825747,661017213525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010), powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354)⟩,⟨powerIntervalFromScaled (155324645164891811/1000000000000000000:ℚ) (663657085562,666227195345), powerIntervalFromScaled (197945677457243821/1000000000000000000:ℚ) (944787547657,947969172545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25224277910820,25331069788900), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (552979572444390937/1000000000000000000:ℚ) (4219146969646,4224338137004), powerIntervalFromScaled (37566607257455029/62500000000000000:ℚ) (4764014549548,4769050680718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (18122668189398,18171937543479), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (7554449936082471/62500000000000000:ℚ) (460566301895,462590642892), powerIntervalFromScaled (157181399697809063/1000000000000000000:ℚ) (675244473668,677842738765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459)⟩,⟨powerIntervalFromScaled (156814151833090937/1000000000000000000:ℚ) (672947616945,675540323809), powerIntervalFromScaled (12486630756936279/62500000000000000:ℚ) (957609960618,960816309755)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25618823024902,25729108630231)⟩,⟨powerIntervalFromScaled (69514795848853871/125000000000000000:ℚ) (4254076027153,4259260133315), powerIntervalFromScaled (604585905737561673/1000000000000000000:ℚ) (4804709774138,4809730629912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18397941278062,18449228945541)⟩,⟨powerIntervalFromScaled (123402062731438327/1000000000000000000:ℚ) (474680235831,476746106836), powerIntervalFromScaled (19999100107808629/125000000000000000:ℚ) (692908653750,695549294793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459), powerIntervalFromScaled (17197083823/12092928000:ℚ) (21622311355238,21698581825522)⟩,⟨powerIntervalFromScaled (19776335342878871/125000000000000000:ℚ) (681694913367,684308728520), powerIntervalFromScaled (201533225266661673/1000000000000000000:ℚ) (969832483230,973062171668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25618823024902,25729108630231), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856)⟩,⟨powerIntervalFromScaled (559165168989002219/1000000000000000000:ℚ) (4288067594837,4293244437024), powerIntervalFromScaled (304006931045216451/500000000000000000:ℚ) (4844442855757,4849448323567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18397941278062,18449228945541), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013)⟩,⟨powerIntervalFromScaled (63026271546933549/500000000000000000:ℚ) (489603580783,491712711450), powerIntervalFromScaled (162923005694997781/1000000000000000000:ℚ) (711470719876,714155198046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17197083823/12092928000:ℚ) (21622311355238,21698581825522), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784)⟩,⟨powerIntervalFromScaled (159514002022602219/1000000000000000000:ℚ) (689890243909,692523689881), powerIntervalFromScaled (101593411791616451/500000000000000000:ℚ) (981445318457,984696978206)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (54504646477881549/100000000000000000:ℚ) (4131269621273,4136476724040), powerIntervalFromScaled (631547821832449447/1000000000000000000:ℚ) (5119971448827,5124857640941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (114757688607350553/1000000000000000000:ℚ) (427030022975,428953168112), powerIntervalFromScaled (18304554756648451/100000000000000000:ℚ) (843001207401,845977460032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171)⟩,⟨powerIntervalFromScaled (14365059903881549/100000000000000000:ℚ) (592265340988,594655403115), powerIntervalFromScaled (223168177745549447/1000000000000000000:ℚ) (1125133559912,1128641525800)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621)⟩,⟨powerIntervalFromScaled (550325591223378687/1000000000000000000:ℚ) (4189683531660,4194880335123), powerIntervalFromScaled (638110070974365943/1000000000000000000:ℚ) (5197647603342,5202496302971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116)⟩,⟨powerIntervalFromScaled (120544322876134057/1000000000000000000:ℚ) (458753164536,460772125997), powerIntervalFromScaled (189854664491421313/1000000000000000000:ℚ) (889064496922,892135745263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943)⟩,⟨powerIntervalFromScaled (145436694761278687/1000000000000000000:ℚ) (603022275291,605440218372), powerIntervalFromScaled (226172660406565943/1000000000000000000:ℚ) (1147265409124,1150810435349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (555231853730558111/1000000000000000000:ℚ) (4244201607551,4249387751479), powerIntervalFromScaled (322149796278915417/500000000000000000:ℚ) (5271246941715,5276058590811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (63406812444384583/500000000000000000:ℚ) (493915478837,496036986865), powerIntervalFromScaled (197144195772941889/1000000000000000000:ℚ) (939220481872,942391295158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980)⟩,⟨powerIntervalFromScaled (146845106059058111/1000000000000000000:ℚ) (611547246127,613987090167), powerIntervalFromScaled (114399642197615417/500000000000000000:ℚ) (1166724199937,1170301306563)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805)⟩,⟨powerIntervalFromScaled (27988171712100491/50000000000000000:ℚ) (4294752079234,4299927447690), powerIntervalFromScaled (162528604074819103/250000000000000000:ℚ) (5340685568063,5345460919016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683)⟩,⟨powerIntervalFromScaled (33391931503230897/250000000000000000:ℚ) (532694836991,534925298533), powerIntervalFromScaled (10245805515404509/50000000000000000:ℚ) (993635941757,996910454976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129)⟩,⟨powerIntervalFromScaled (7393702152175491/50000000000000000:ℚ) (617798961800,620254758689), powerIntervalFromScaled (57761527207919103/250000000000000000:ℚ) (1183450509819,1187054821490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27435543964167,27562271552805), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165)⟩,⟨powerIntervalFromScaled (140979635632533271/250000000000000000:ℚ) (4341267493946,4346432197968), powerIntervalFromScaled (655552602205734767/1000000000000000000:ℚ) (5405883708634,5410623807379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (140808726393265233/1000000000000000000:ℚ) (575275593953,577621049658), powerIntervalFromScaled (53293087067991729/250000000000000000:ℚ) (1052483472202,1055865348100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600)⟩,⟨powerIntervalFromScaled (37130435822783271/250000000000000000:ℚ) (621744530413,624210348853), powerIntervalFromScaled (232911222749234767/1000000000000000000:ℚ) (1197391765438,1201018494300)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (264732833069837231/500000000000000000:ℚ) (3960375299275,3965605713583), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (130072285593812769/500000000000000000:ℚ) (1406661324361,1410598110783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (55278360896487231/500000000000000000:ℚ) (404451121681,406304031015), powerIntervalFromScaled (273165583571275177/1000000000000000000:ℚ) (1510380071037,1514453602714)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T29Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T29Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T29Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T29Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T29Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T29Pack4Fast.wy smallRowParametersB9T29Pack4Fast.wz smallRowParametersB9T29Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7904588273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6827972273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-442761/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8157661273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7856365273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-618169/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7093356273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5727244273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-98639/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7627763273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5244555273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-19423/100000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T26Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T27Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB9T28Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB9T29Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
