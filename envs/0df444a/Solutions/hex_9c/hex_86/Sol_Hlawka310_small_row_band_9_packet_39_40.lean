-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_39_40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:18:59.97251+00:00
-- url     : https://prove2.me/submissions/526e9fef-f1fa-4b9c-a4ad-1d7d5c26fd65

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

def smallRowParametersB9T39Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9348070273129/8000000000000:ℚ),(4688102273129/8000000000000:ℚ),(-84091/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1778625840607,1792640913056)⟩,⟨powerIntervalFromScaled (88931292030237231/500000000000000000:ℚ) (808458019286,811360685623), powerIntervalFromScaled (121046430932834049/125000000000000000:ℚ) (9542637989042,9543274573129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (273875517/1070728000:ℚ) (498107305402,504945110030)⟩,⟨powerIntervalFromScaled (24905365269987231/500000000000000000:ℚ) (126617341415,127408077298), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187)⟩,⟨powerIntervalFromScaled (77113775280487231/500000000000000000:ℚ) (656840102744,659393513761), powerIntervalFromScaled (121046430932834049/125000000000000000:ℚ) (9542637989042,9543274573129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1778625840607,1792640913056), powerIntervalFromScaled (723704047/3212184000:ℚ) (376767376196,382424480047)⟩,⟨powerIntervalFromScaled (141195636695190771/250000000000000000:ℚ) (4350959517660,4356121909988), powerIntervalFromScaled (1061526300124896209/1000000000000000000:ℚ) (10907305241853,10908657029564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (498107305402,504945110030), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (132175477791715771/250000000000000000:ℚ) (3952056587664,3957287872154), powerIntervalFromScaled (932756719822296209/1000000000000000000:ℚ) (9035745638255,9037051224577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187), powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324)⟩,⟨powerIntervalFromScaled (136718207523290771/250000000000000000:ℚ) (4151449388503,4156653065453), powerIntervalFromScaled (1037805804437996209/1000000000000000000:ℚ) (10554595486371,10555408442373)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (376767376196,382424480047), powerIntervalFromScaled (11935197/2141456000:ℚ) (110018306,115878739)⟩,⟨powerIntervalFromScaled (220135883914541113/250000000000000000:ℚ) (8308505334839,8310699427009), powerIntervalFromScaled (1112518122539615623/1000000000000000000:ℚ) (11677658574286,11680243215433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053)⟩,⟨powerIntervalFromScaled (216289745281691113/250000000000000000:ℚ) (8097903489123,8100338301963), powerIntervalFromScaled (1075919190791215623/1000000000000000000:ℚ) (11123077192888,11124766684303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324), powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313)⟩,⟨powerIntervalFromScaled (218811461775191113/250000000000000000:ℚ) (8235793107165,8238071179030), powerIntervalFromScaled (1094398406567315623/1000000000000000000:ℚ) (11402037780685,11404172722492)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (110018306,115878739), powerIntervalFromScaled (1626436049/25697472000:ℚ) (23065480071,23710954238)⟩,⟨powerIntervalFromScaled (535579471456973787/500000000000000000:ℚ) (11051567503359,11053144406768), powerIntervalFromScaled (1099313362021773797/1000000000000000000:ℚ) (11476596183800,11478851844069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053), powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415)⟩,⟨powerIntervalFromScaled (522151815548123787/500000000000000000:ℚ) (10650853693850,10651812054747), powerIntervalFromScaled (1084218858416773797/1000000000000000000:ℚ) (11248101070825,11249988981416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313), powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489)⟩,⟨powerIntervalFromScaled (528176516694423787/500000000000000000:ℚ) (10830073263386,10831305652008), powerIntervalFromScaled (1094140574190073797/1000000000000000000:ℚ) (11398130734737,11400259369771)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (1626436049/25697472000:ℚ) (23065480071,23710954238), powerIntervalFromScaled (1578695261/17131648000:ℚ) (52710624081,53982521522)⟩,⟨powerIntervalFromScaled (136680910132623919/125000000000000000:ℚ) (11387627038588,11389738727995), powerIntervalFromScaled (1106390442447939909/1000000000000000000:ℚ) (11584219716205,11586650850851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415), powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736)⟩,⟨powerIntervalFromScaled (132610139217448919/125000000000000000:ℚ) (10897663861891,10899000701415), powerIntervalFromScaled (1079938251425739909/1000000000000000000:ℚ) (11183564667063,11185349905734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489), powerIntervalFromScaled (80847089/428291200:ℚ) (255291008728,259583011794)⟩,⟨powerIntervalFromScaled (134110904004223919/125000000000000000:ℚ) (11077513648051,11079131325997), powerIntervalFromScaled (1091835815294239909/1000000000000000000:ℚ) (11363224318394,11365296692335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1578695261/17131648000:ℚ) (52710624081,53982521522), powerIntervalFromScaled (1554824867/12848736000:ℚ) (95985660658,98034321571)⟩,⟨powerIntervalFromScaled (549268849377468773/500000000000000000:ℚ) (11464819515091,11467056061451), powerIntervalFromScaled (138849246226445371/125000000000000000:ℚ) (11651343859189,11653885160606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736), powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121)⟩,⟨powerIntervalFromScaled (530192417399968773/500000000000000000:ℚ) (10890249502158,10891574854604), powerIntervalFromScaled (134832932063407871/125000000000000000:ℚ) (11164367709846,11166122510366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (255291008728,259583011794), powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008)⟩,⟨powerIntervalFromScaled (535802339805618773/500000000000000000:ℚ) (11058257358579,11059844766818), powerIntervalFromScaled (136316991418357871/125000000000000000:ℚ) (11343551862994,11345592596968)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1554824867/12848736000:ℚ) (95985660658,98034321571), powerIntervalFromScaled (453089009/3023232000:ℚ) (153662011189,156606358999)⟩,⟨powerIntervalFromScaled (550080065517567907/500000000000000000:ℚ) (11489456743197,11491733296293), powerIntervalFromScaled (1111918003802681561/1000000000000000000:ℚ) (11668497215075,11671066758048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121), powerIntervalFromScaled (2356559423/8565824000:ℚ) (584682838798,592277527097)⟩,⟨powerIntervalFromScaled (528296507112667907/500000000000000000:ℚ) (10833652155386,10834890059554), powerIntervalFromScaled (1074220821996381561/1000000000000000000:ℚ) (11097547316162,11099196536580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008), powerIntervalFromScaled (543162403/2141456000:ℚ) (488973361596,495727480690)⟩,⟨powerIntervalFromScaled (533124009433017907/500000000000000000:ℚ) (10977945549313,10979407230004), powerIntervalFromScaled (1085330190319881561/1000000000000000000:ℚ) (11264874987196,11266789670432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (453089009/3023232000:ℚ) (153662011189,156606358999), powerIntervalFromScaled (1530954473/8565824000:ℚ) (226373134401,230304780548)⟩,⟨powerIntervalFromScaled (1098338215791658643/1000000000000000000:ℚ) (11461791434420,11464023068902), powerIntervalFromScaled (221958753663764219/200000000000000000:ℚ) (11636086885332,11638603097754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (584682838798,592277527097), powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173)⟩,⟨powerIntervalFromScaled (1049566223529158643/1000000000000000000:ℚ) (10729013113328,10730090454716), powerIntervalFromScaled (213338337111584219/200000000000000000:ℚ) (10984590442795,10986062494237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (488973361596,495727480690), powerIntervalFromScaled (306312941/1070728000:ℚ) (637190962847,645215431538)⟩,⟨powerIntervalFromScaled (1056847150692658643/1000000000000000000:ℚ) (10837442556554,10838686304075), powerIntervalFromScaled (215252526655624219/200000000000000000:ℚ) (11128242047715,11129939696397)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/8565824000:ℚ) (226373134401,230304780548), powerIntervalFromScaled (379754819/1606092000:ℚ) (418998361403,425084232182)⟩,⟨powerIntervalFromScaled (27064510434464363/25000000000000000:ℚ) (11223385471640,11225233999125), powerIntervalFromScaled (552526343280062769/500000000000000000:ℚ) (11563851961653,11566249777729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (25603517645354363/25000000000000000:ℚ) (10353055685642,10353568278275), powerIntervalFromScaled (528372950433662769/500000000000000000:ℚ) (10835932383380,10837173802563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (637190962847,645215431538), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (25603517645354363/25000000000000000:ℚ) (10353055685642,10353568278275), powerIntervalFromScaled (531985451857762769/500000000000000000:ℚ) (10943860478686,10945269052905)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (418998361403,425084232182), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1004792368123,1015341983908)⟩,⟨powerIntervalFromScaled (2565389504023/2500000000000:ℚ) (10382698948943,10383255371111), powerIntervalFromScaled (548829698462332093/500000000000000000:ℚ) (11451489077426,11453704008923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296)⟩,⟨powerIntervalFromScaled (1189914719713/1250000000000:ℚ) (9307580343966,9308532051387), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432)⟩,⟨powerIntervalFromScaled (579147559973/625000000000:ℚ) (8949510161160,8950925595048), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1004792368123,1015341983908), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1875645470808,1889968704675)⟩,⟨powerIntervalFromScaled (118789762164104629/125000000000000000:ℚ) (9284606885846,9285588942232), powerIntervalFromScaled (540685362424976213/500000000000000000:ℚ) (11205148375858,11206967893284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259)⟩,⟨powerIntervalFromScaled (108230400231804629/125000000000000000:ℚ) (8107233837709,8109658149397), powerIntervalFromScaled (503740780864026213/500000000000000000:ℚ) (10109007502307,10109163895482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432), powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167)⟩,⟨powerIntervalFromScaled (100002232407954629/125000000000000000:ℚ) (7225251380025,7228598163542), powerIntervalFromScaled (491131701681376213/500000000000000000:ℚ) (9742694588023,9743056473267)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1875645470808,1889968704675), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3048393757369,3064899195285)⟩,⟨powerIntervalFromScaled (874614405936584377/1000000000000000000:ℚ) (8227139776915,8229427782346), powerIntervalFromScaled (1071744337374621379/1000000000000000000:ℚ) (11060353677406,11061944378606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106)⟩,⟨powerIntervalFromScaled (786114895654484377/1000000000000000000:ℚ) (7043082077940,7046600877045), powerIntervalFromScaled (987451384180221379/1000000000000000000:ℚ) (9817739099973,9817996427037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167), powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353)⟩,⟨powerIntervalFromScaled (663640730729784377/1000000000000000000:ℚ) (5503309217339,5507994555887), powerIntervalFromScaled (921682258248721379/1000000000000000000:ℚ) (8879904033395,8881407270292)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3048393757369,3064899195285), powerIntervalFromScaled (968151347/1511616000:ℚ) (3752354857375,3769110628892)⟩,⟨powerIntervalFromScaled (110139146929509929/125000000000000000:ℚ) (8316335719174,8318520713407), powerIntervalFromScaled (201464628373781381/200000000000000000:ℚ) (10106695475787,10106848534396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4632976743190,4649207585947)⟩,⟨powerIntervalFromScaled (99137934966322429/125000000000000000:ℚ) (7134470601976,7137903934092), powerIntervalFromScaled (183768980289841381/200000000000000000:ℚ) (8840113290640,8841666372209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353), powerIntervalFromScaled (862020773/1070728000:ℚ) (6206472821263,6219943965187)⟩,⟨powerIntervalFromScaled (79503730225822429/125000000000000000:ℚ) (5172984630198,5177845414390), powerIntervalFromScaled (159250653140401381/200000000000000000:ℚ) (7175780377596,7179174528424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3752354857375,3769110628892), powerIntervalFromScaled (747574441/1070728000:ℚ) (4536758137571,4553086215742)⟩,⟨powerIntervalFromScaled (213833796830887313/250000000000000000:ℚ) (7964313841254,7966897320486), powerIntervalFromScaled (249897347682608887/250000000000000000:ℚ) (9994019539872,9994028058932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4632976743190,4649207585947), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675)⟩,⟨powerIntervalFromScaled (192389506732562313/250000000000000000:ℚ) (6828051588317,6831764786182), powerIntervalFromScaled (227881800537233887/250000000000000000:ℚ) (8737749768502,8739429903723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6206472821263,6219943965187), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (143398421836087313/250000000000000000:ℚ) (4450184787967,4455321756351), powerIntervalFromScaled (188544398585408887/250000000000000000:ℚ) (6630182913807,6634066483882)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4536758137571,4553086215742), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5403005259751,5418145755904)⟩,⟨powerIntervalFromScaled (831303215590303791/1000000000000000000:ℚ) (7640467709369,7643398237893), powerIntervalFromScaled (993872808989905197/1000000000000000000:ℚ) (9910875039585,9911001467599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788)⟩,⟨powerIntervalFromScaled (749550646201903791/1000000000000000000:ℚ) (6571015353748,6574948247640), powerIntervalFromScaled (907978170132305197/1000000000000000000:ℚ) (8688238967293,8689979944211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8622057744965,8627870238113)⟩,⟨powerIntervalFromScaled (510330767369403791/1000000000000000000:ℚ) (3753623643530,3758868168101), powerIntervalFromScaled (711524606070305197/1000000000000000000:ℚ) (6091114142841,6095418448218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5403005259751,5418145755904), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6352407867343,6365523262711)⟩,⟨powerIntervalFromScaled (202290307217214683/250000000000000000:ℚ) (7345848113554,7349077414703), powerIntervalFromScaled (495130682607620487/500000000000000000:ℚ) (9858460963648,9858661211641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989)⟩,⟨powerIntervalFromScaled (183317608460264683/250000000000000000:ℚ) (6364158189210,6368257518267), powerIntervalFromScaled (454169045910070487/500000000000000000:ℚ) (8693256038157,8694990868056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8622057744965,8627870238113), powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333)⟩,⟨powerIntervalFromScaled (111590345876664683/250000000000000000:ℚ) (3088347529479,3093522351138), powerIntervalFromScaled (334178058346920487/500000000000000000:ℚ) (5560359492762,5565011621829)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6352407867343,6365523262711), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7386199644314,7396378514361)⟩,⟨powerIntervalFromScaled (394517485034852573/500000000000000000:ℚ) (7081222467270,7084705801296), powerIntervalFromScaled (988832268437317303/1000000000000000000:ℚ) (9837744084210,9837973400634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045)⟩,⟨powerIntervalFromScaled (360442361400652573/500000000000000000:ℚ) (6208181006098,6212399518189), powerIntervalFromScaled (912732082968517303/1000000000000000000:ℚ) (8754578510104,8756237874176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523)⟩,⟨powerIntervalFromScaled (190535153826752573/500000000000000000:ℚ) (2452919203794,2457835926973), powerIntervalFromScaled (624723840696217303/1000000000000000000:ℚ) (5039587215637,5044510439812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7386199644314,7396378514361), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8505546032257,8511806354994)⟩,⟨powerIntervalFromScaled (771035985021430427/1000000000000000000:ℚ) (6847161312951,6850857620543), powerIntervalFromScaled (247413556601859229/250000000000000000:ℚ) (9849657916172,9849870523543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262)⟩,⟨powerIntervalFromScaled (712543634894630427/1000000000000000000:ℚ) (6103825203677,6108120347611), powerIntervalFromScaled (230318261408409229/250000000000000000:ℚ) (8874161829655,8875672275332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523), powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731)⟩,⟨powerIntervalFromScaled (315110283547730427/1000000000000000000:ℚ) (1859730674272,1864193633088), powerIntervalFromScaled (145347404183934229/250000000000000000:ℚ) (4538559988005,4543671656605)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8505546032257,8511806354994), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9711552183484,9712844301815)⟩,⟨powerIntervalFromScaled (94408058809390951/125000000000000000:ℚ) (6644105545629,6647977399882), powerIntervalFromScaled (992789076726158589/1000000000000000000:ℚ) (9895137327028,9895285961564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776)⟩,⟨powerIntervalFromScaled (88537455672378451/125000000000000000:ℚ) (6050941741454,6055274752233), powerIntervalFromScaled (934063846023658589/1000000000000000000:ℚ) (9054195732608,9055477664545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438)⟩,⟨powerIntervalFromScaled (31069282326603451/125000000000000000:ℚ) (1316308947663,1320117739194), powerIntervalFromScaled (537827573569058589/1000000000000000000:ℚ) (4051809602653,4057028823183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9711552183484,9712844301815), powerIntervalFromScaled (4473511449/4282912000:ℚ) (11000478851496,11005269558661)⟩,⟨powerIntervalFromScaled (370666143500779471/500000000000000000:ℚ) (6466333239007,6470351536474), powerIntervalFromScaled (998293000289209063/1000000000000000000:ℚ) (9975145177009,9975180548846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491)⟩,⟨powerIntervalFromScaled (353940303859279471/500000000000000000:ℚ) (6045728031093,6050064739568), powerIntervalFromScaled (951282663416109063/1000000000000000000:ℚ) (9298336985678,9299300913702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438), powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019)⟩,⟨powerIntervalFromScaled (90731941132879471/500000000000000000:ℚ) (832411810768,835365723884), powerIntervalFromScaled (494075938841609063/1000000000000000000:ℚ) (3580745693966,3585989592731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (11000478851496,11005269558661), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12375650770359,12387701464757)⟩,⟨powerIntervalFromScaled (729554810809838327/1000000000000000000:ℚ) (6317238857205,6321374616138), powerIntervalFromScaled (1006696517209341889/1000000000000000000:ℚ) (10097551949108,10097691827689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491), powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092)⟩,⟨powerIntervalFromScaled (711790483676338327/1000000000000000000:ℚ) (6094429819633,6098731738888), powerIntervalFromScaled (973413663032441889/1000000000000000000:ℚ) (9615099926766,9615637695812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019), powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267)⟩,⟨powerIntervalFromScaled (113893981758838327/1000000000000000000:ℚ) (422356529754,424265280245), powerIntervalFromScaled (450171512340141889/1000000000000000000:ℚ) (3126821767708,3132005802389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12375650770359,12387701464757), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (508907461482162769/500000000000000000:ℚ) (10260171938990,10260547983891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (500074559150662769/500000000000000000:ℚ) (10002169066979,10002172162448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (203073715920362769/500000000000000000:ℚ) (2691537745591,2696576039000)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T39Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T39Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (281975899/377904000:ℚ) (5250819658229,5266217567411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263310878370662769/500000000000000000:ℚ) (3929427666552,3934661191759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2638880312946,2654908779208)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (285940783222312769/500000000000000000:ℚ) (4430849152376,4435991324482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5250819658229,5266217567411), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357180242996396209/1000000000000000000:ℚ) (2232165732986,2236940545201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2638880312946,2654908779208), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (39778834652415771/250000000000000000:ℚ) (687380172087,690007620366), powerIntervalFromScaled (618374177524696209/1000000000000000000:ℚ) (4965149453626,4970105342451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444), powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (311838055103796209/1000000000000000000:ℚ) (1831666980285,1836102372780)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6722176197035,6734322921398)⟩,⟨powerIntervalFromScaled (51780707848066113/250000000000000000:ℚ) (1009260566707,1012564059185), powerIntervalFromScaled (47048279427290071/125000000000000000:ℚ) (2409124151638,2414015058590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (113612059412441113/250000000000000000:ℚ) (3170185074738,3175378684798), powerIntervalFromScaled (78880159704752571/125000000000000000:ℚ) (5113990836373,5118879845925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195)⟩,⟨powerIntervalFromScaled (18551838778141113/250000000000000000:ℚ) (226292054646,227516946032), powerIntervalFromScaled (34386581945240071/125000000000000000:ℚ) (1525925503601,1530018637397)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6722176197035,6734322921398), powerIntervalFromScaled (4366528973/5139494400:ℚ) (6986748135904,6998144863264)⟩,⟨powerIntervalFromScaled (296256629218178621/1000000000000000000:ℚ) (1699889235773,1704186823736), powerIntervalFromScaled (36820342501313903/100000000000000000:ℚ) (2333213122149,2338056579965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266)⟩,⟨powerIntervalFromScaled (539163046117978621/1000000000000000000:ℚ) (4066472963649,4071690113758), powerIntervalFromScaled (61597073350933903/100000000000000000:ℚ) (4937064369311,4942032170675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273)⟩,⟨powerIntervalFromScaled (146372366617278621/1000000000000000000:ℚ) (608681620629,611114121834), powerIntervalFromScaled (23486539117093903/100000000000000000:ℚ) (1212053463713,1215703518339)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (4366528973/5139494400:ℚ) (6986748135904,6998144863264), powerIntervalFromScaled (44045044549/51394944000:ℚ) (7121125572121,7132123872646)⟩,⟨powerIntervalFromScaled (81546915385394511/250000000000000000:ℚ) (1955719579798,1960272314211), powerIntervalFromScaled (89950322535640939/250000000000000000:ℚ) (2256065102618,2260856728808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992)⟩,⟨powerIntervalFromScaled (141663129676744511/250000000000000000:ℚ) (4371959232827,4377116510987), powerIntervalFromScaled (150799821986015939/250000000000000000:ℚ) (4788666798864,4793693735398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398)⟩,⟨powerIntervalFromScaled (41890638991594511/250000000000000000:ℚ) (741173508296,743926702355), powerIntervalFromScaled (52352263220865939/250000000000000000:ℚ) (1025528452445,1028861750392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (44045044549/51394944000:ℚ) (7121125572121,7132123872646), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (20677754030643051/62500000000000000:ℚ) (1996518220556,2001107058079), powerIntervalFromScaled (362163117322815623/1000000000000000000:ℚ) (2277669054932,2282475569428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (603142639353915623/1000000000000000000:ℚ) (4788011740251,4793038923447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695)⟩,⟨powerIntervalFromScaled (10206658122018051/62500000000000000:ℚ) (713911604617,716601795454), powerIntervalFromScaled (202984012859015623/1000000000000000000:ℚ) (980018696016,983267667233)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (17845870711/20557977600:ℚ) (7325312867366,7335683829014)⟩,⟨powerIntervalFromScaled (169980827718173787/500000000000000000:ℚ) (2077165026618,2081821753805), powerIntervalFromScaled (355655833967037787/1000000000000000000:ℚ) (2218302536595,2223067428644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (37350239243/51394944000:ℚ) (4954736690845,4970577502913)⟩,⟨powerIntervalFromScaled (288236144023223787/500000000000000000:ℚ) (4482753347380,4487881280425), powerIntervalFromScaled (594060090378337787/1000000000000000000:ℚ) (4683349584231,4688414526252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9052167899639,9056266201079)⟩,⟨powerIntervalFromScaled (83951709114923787/500000000000000000:ℚ) (743370710293,746128919085), powerIntervalFromScaled (187516024954137787/1000000000000000000:ℚ) (873157214139,876196051513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (17845870711/20557977600:ℚ) (7325312867366,7335683829014), powerIntervalFromScaled (2635562011/3023232000:ℚ) (7394075469830,7404229325937)⟩,⟨powerIntervalFromScaled (340245679527514749/1000000000000000000:ℚ) (2079693309313,2084352091734), powerIntervalFromScaled (88835269478810907/250000000000000000:ℚ) (2215443473619,2220206304450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (4954736690845,4970577502913), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016)⟩,⟨powerIntervalFromScaled (575360086419614749/1000000000000000000:ℚ) (4470161046457,4475292513027), powerIntervalFromScaled (148099673891835907/250000000000000000:ℚ) (4664283211169,4669354675157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9052167899639,9056266201079), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905)⟩,⟨powerIntervalFromScaled (163623671630714749/1000000000000000000:ℚ) (715931985387,718626895723), powerIntervalFromScaled (45663893671985907/250000000000000000:ℚ) (840386406523,843357160693)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180)⟩ ![
    ⟨⟨powerIntervalFromScaled (2635562011/3023232000:ℚ) (7394075469830,7404229325937), powerIntervalFromScaled (29996287731/34263296000:ℚ) (7463188654587,7473121378613)⟩,⟨powerIntervalFromScaled (42493805756104791/125000000000000000:ℚ) (2077065264365,2081721910365), powerIntervalFromScaled (354455010745045883/1000000000000000000:ℚ) (2207401159300,2212158163858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5120729515805,5136331616918)⟩,⟨powerIntervalFromScaled (71703677777292291/125000000000000000:ℚ) (4450588636660,4455725495080), powerIntervalFromScaled (590126541650345883/1000000000000000000:ℚ) (4638247203155,4643327393790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9282267440846,9285410410206)⟩,⟨powerIntervalFromScaled (19840192861192291/125000000000000000:ℚ) (684903565996,687525083717), powerIntervalFromScaled (177180171081545883/1000000000000000000:ℚ) (803943766634,806836662572)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180), powerIntervalFromScaled (25/128:ℚ) (275173169308,279704069735)⟩ ![
    ⟨⟨powerIntervalFromScaled (29996287731/34263296000:ℚ) (7463188654587,7473121378613), powerIntervalFromScaled (36071496241/41115955200:ℚ) (7497876808066,7507697450449)⟩,⟨powerIntervalFromScaled (17127465280379629/50000000000000000:ℚ) (2100234953965,2104910272626), powerIntervalFromScaled (87585032852901537/250000000000000000:ℚ) (2170173239385,2174902727320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5120729515805,5136331616918), powerIntervalFromScaled (76109640061/102789888000:ℚ) (5162694248578,5178232101737)⟩,⟨powerIntervalFromScaled (28774792023939629/50000000000000000:ℚ) (4471697453271,4476828491414), powerIntervalFromScaled (146146511322451537/250000000000000000:ℚ) (4574952047649,4580052582731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9282267440846,9285410410206), powerIntervalFromScaled (33216698623/34263296000:ℚ) (9340284861215,9343182851416)⟩,⟨powerIntervalFromScaled (7950038275544629/50000000000000000:ℚ) (686659325630,689285049065), powerIntervalFromScaled (42108063196426537/250000000000000000:ℚ) (746783616164,749549595939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/128:ℚ) (275173169308,279704069735), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (36071496241/41115955200:ℚ) (7497876808066,7507697450449), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7532652718282,7542360265613)⟩,⟨powerIntervalFromScaled (68382405039750757/200000000000000000:ℚ) (2094545935301,2099216703049), powerIntervalFromScaled (349536683045773797/1000000000000000000:ℚ) (2162927520050,2167651547002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76109640061/102789888000:ℚ) (5162694248578,5178232101737), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446)⟩,⟨powerIntervalFromScaled (114823257743090757/200000000000000000:ℚ) (4456091980278,4461227334993), powerIntervalFromScaled (583054938994573797/1000000000000000000:ℚ) (4557508688833,4562614612067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33216698623/34263296000:ℚ) (9340284861215,9343182851416), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118)⟩,⟨powerIntervalFromScaled (31206609189650757/200000000000000000:ℚ) (668070559614,670651427163), powerIntervalFromScaled (165295877730873797/1000000000000000000:ℚ) (726614470493,729334199714)⟩⟩]))

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (23/128:ℚ) (229054751934,233020498685)⟩ ![
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7532652718282,7542360265613), powerIntervalFromScaled (60372330281/68526592000:ℚ) (7567516422159,7577109858777)⟩,⟨powerIntervalFromScaled (42641818416936419/125000000000000000:ℚ) (2087611924792,2092277115897), powerIntervalFromScaled (174297226425477377/500000000000000000:ℚ) (2154439912437,2159157498386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446), powerIntervalFromScaled (76673304691/102789888000:ℚ) (5247184517719,5262588333043)⟩,⟨powerIntervalFromScaled (71573337488611419/125000000000000000:ℚ) (4438809297285,4443949341635), powerIntervalFromScaled (290687568848827377/500000000000000000:ℚ) (4538395348286,4543507066312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118), powerIntervalFromScaled (33404586833/34263296000:ℚ) (9456911526775,9459312134854)⟩,⟨powerIntervalFromScaled (19114289965973919/125000000000000000:ℚ) (648709197083,651242558526), powerIntervalFromScaled (81004886370677377/500000000000000000:ℚ) (705669143014,708339995052)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/128:ℚ) (229054751934,233020498685), powerIntervalFromScaled (11/64:ℚ) (207715050041,211405283675)⟩ ![
    ⟨⟨powerIntervalFromScaled (60372330281/68526592000:ℚ) (7567516422159,7577109858777), powerIntervalFromScaled (90748372831/102789888000:ℚ) (7602467956560,7611946264556)⟩,⟨powerIntervalFromScaled (68043576985638247/200000000000000000:ℚ) (2079445848998,2084104430453), powerIntervalFromScaled (347514539306026471/1000000000000000000:ℚ) (2144724930009,2149435085001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76673304691/102789888000:ℚ) (5247184517719,5262588333043), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5289710330089,5305044339136)⟩,⟨powerIntervalFromScaled (114181615494038247/200000000000000000:ℚ) (4419866945974,4425012020188), powerIntervalFromScaled (579547729750026471/1000000000000000000:ℚ) (4517631110574,4522748993948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33404586833/34263296000:ℚ) (9456911526775,9459312134854), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9515520994596,9517669185924)⟩,⟨powerIntervalFromScaled (29929118558278247/200000000000000000:ℚ) (628609289140,631092458611), powerIntervalFromScaled (158575028844426471/1000000000000000000:ℚ) (683982845470,686602155145)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (207715050041,211405283675), powerIntervalFromScaled (21/128:ℚ) (187508308108,190928351114)⟩ ![
    ⟨⟨powerIntervalFromScaled (90748372831/102789888000:ℚ) (7602467956560,7611946264556), powerIntervalFromScaled (181876500481/205579776000:ℚ) (7637507358286,7646869517504)⟩,⟨powerIntervalFromScaled (13566523432594157/40000000000000000:ℚ) (2070061609045,2074712538379), powerIntervalFromScaled (86574519986742237/250000000000000000:ℚ) (2133798070744,2138499792822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5289710330089,5305044339136), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5332423444315,5347685777946)⟩,⟨powerIntervalFromScaled (22763258390826157/40000000000000000:ℚ) (4399283423641,4404433832381), powerIntervalFromScaled (144393460648517237/250000000000000000:ℚ) (4495236042018,4500360422564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9515520994596,9517669185924), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9574328033780,9576221315392)⟩,⟨powerIntervalFromScaled (5849116241042157/40000000000000000:ℚ) (607806779561,610237035250), powerIntervalFromScaled (38748194035842237/250000000000000000:ℚ) (661592634174,664157697518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (187508308108,190928351114), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (181876500481/205579776000:ℚ) (7637507358286,7646869517504), powerIntervalFromScaled (607520851/685265920:ℚ) (7672634664075,7681879652118)⟩,⟨powerIntervalFromScaled (168985617780712667/500000000000000000:ℚ) (2059474091179,2064116314363), powerIntervalFromScaled (344946254626439909/1000000000000000000:ℚ) (2121675830956,2126368104191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5332423444315,5347685777946), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314)⟩,⟨powerIntervalFromScaled (283553961470912667/500000000000000000:ℚ) (4377078202798,4382234212499), powerIntervalFromScaled (575454646023539909/1000000000000000000:ℚ) (4471231214422,4476362382655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9574328033780,9576221315392), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9633332755018,9634968627086)⟩,⟨powerIntervalFromScaled (71331169032312667/500000000000000000:ℚ) (586339587785,588714172012), powerIntervalFromScaled (151264187077039909/1000000000000000000:ℚ) (638537488587,641045562956)⟩⟩]))

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondLRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (9/64:ℚ) (133578812401,136225042683)⟩ ![
    ⟨⟨powerIntervalFromScaled (607520851/685265920:ℚ) (7672634664075,7681879652118), powerIntervalFromScaled (91507882469/102789888000:ℚ) (7743153134495,7752160704039)⟩,⟨powerIntervalFromScaled (166562530254068773/500000000000000000:ℚ) (2016600049009,2021206218942), powerIntervalFromScaled (345362984496851631/1000000000000000000:ℚ) (2125410469197,2130105663947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5461687966051,5476723977186)⟩,⟨powerIntervalFromScaled (280334366596718773/500000000000000000:ℚ) (4304873289396,4310046398221), powerIntervalFromScaled (575094051165351631/1000000000000000000:ℚ) (4467150652415,4472282956252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9633332755018,9634968627086), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9751935685184,9753049211292)⟩,⟨powerIntervalFromScaled (66518104891418773/500000000000000000:ℚ) (529609909090,531831854997), powerIntervalFromScaled (149293175402551631/1000000000000000000:ℚ) (626454091568,628931825254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (133578812401,136225042683), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (91507882469/102789888000:ℚ) (7743153134495,7752160704039), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7814023660510,7822789695131)⟩,⟨powerIntervalFromScaled (330049068648580773/1000000000000000000:ℚ) (1989533919903,1994116661983), powerIntervalFromScaled (42718714846270371/125000000000000000:ℚ) (2093097794705,2097767400501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5461687966051,5476723977186), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911)⟩,⟨powerIntervalFromScaled (555960142270580773/1000000000000000000:ℚ) (4252313117114,4257497589481), powerIntervalFromScaled (71237029451820371/125000000000000000:ℚ) (4408461129211,4413609176322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9751935685184,9753049211292), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488)⟩,⟨powerIntervalFromScaled (125136861712880773/1000000000000000000:ℚ) (484431538191,486525750813), powerIntervalFromScaled (17608932962657871/125000000000000000:ℚ) (575648984225,577995427890)⟩⟩])

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (7/64:ℚ) (76845730832,78565262268)⟩ ![
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7814023660510,7822789695131), powerIntervalFromScaled (30755797369/34263296000:ℚ) (7885246533841,7893766899281)⟩,⟨powerIntervalFromScaled (163222038503467907/500000000000000000:ℚ) (1957959372189,1962514119876), powerIntervalFromScaled (21101363608050387/62500000000000000:ℚ) (2056373348810,2061013007566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5636671153131,5651378740684)⟩,⟨powerIntervalFromScaled (275341446433317907/500000000000000000:ℚ) (4193646380041,4198842442580), powerIntervalFromScaled (35258990710875387/62500000000000000:ℚ) (4343794257419,4348958361737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991518573253,9991557108917)⟩,⟨powerIntervalFromScaled (58332528021667907/500000000000000000:ℚ) (437407637634,439362486214), powerIntervalFromScaled (8243194825644137/62500000000000000:ℚ) (522982896862,525186462550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (76845730832,78565262268), powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453)⟩ ![
    ⟨⟨powerIntervalFromScaled (30755797369/34263296000:ℚ) (7885246533841,7893766899281), powerIntervalFromScaled (46323573463/51394944000:ℚ) (7956822045247,7965092589464)⟩,⟨powerIntervalFromScaled (80580253748224977/250000000000000000:ℚ) (1922042022387,1926564041727), powerIntervalFromScaled (332991916484381561/1000000000000000000:ℚ) (2015426122041,2020031286647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5636671153131,5651378740684), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5725292528804,5739824333812)⟩,⟨powerIntervalFromScaled (136211960139524977/250000000000000000:ℚ) (4129076853450,4134284320026), powerIntervalFromScaled (557849454555381561/1000000000000000000:ℚ) (4273378458976,4278558487500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991518573253,9991557108917), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10111986063155,10112500280704)⟩,⟨powerIntervalFromScaled (26895061467224977/250000000000000000:ℚ) (388688121700,390490934921), powerIntervalFromScaled (122364712543181561/1000000000000000000:ℚ) (468879072442,470927947249)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (46323573463/51394944000:ℚ) (7956822045247,7965092589464), powerIntervalFromScaled (7783888047/8565824000:ℚ) (8101032140539,8108790515282)⟩,⟨powerIntervalFromScaled (310489642318258643/1000000000000000000:ℚ) (1820141539732,1824565433929), powerIntervalFromScaled (65895552982604219/200000000000000000:ℚ) (1984519568702,1989097913024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5725292528804,5739824333812), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364)⟩,⟨powerIntervalFromScaled (529472996810058643/1000000000000000000:ℚ) (3960455170468,3965685576300), powerIntervalFromScaled (110526143311464219/200000000000000000:ℚ) (4215270417544,4220462343243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10111986063155,10112500280704), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10355198057274,10356848567565)⟩,⟨powerIntervalFromScaled (85683837089958643/1000000000000000000:ℚ) (279021798459,280448392725), powerIntervalFromScaled (22792272624444219/200000000000000000:ℚ) (422720548249,424630422583)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7783888047/8565824000:ℚ) (8101032140539,8108790515282), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (7126270739659363/25000000000000000:ℚ) (1607046290122,1611238099047), powerIntervalFromScaled (158793392973162769/500000000000000000:ℚ) (1881058680748,1885542185118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (268604990417912769/500000000000000000:ℚ) (4045034111029,4050254262715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10355198057274,10356848567565), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (989449201641863/25000000000000000:ℚ) (90577702183,91186879615), powerIntervalFromScaled (46085097136412769/500000000000000000:ℚ) (310313577493,311852925385)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (4081821433/4282912000:ℚ) (8996066794879,9000394028832)⟩,⟨powerIntervalFromScaled (71140811599/312500000000:ℚ) (1158201771143,1161764884882), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689)⟩,⟨powerIntervalFromScaled (4219974231311/10000000000000:ℚ) (2845891791642,2850992476759), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24526923723/400000000000:ℚ) (171383126514,172379054106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (8996066794879,9000394028832), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (22127294859704629/125000000000000000:ℚ) (802874520179,805765096606), powerIntervalFromScaled (141121641087176213/500000000000000000:ℚ) (1584042452361,1588206886058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (43960687131029629/125000000000000000:ℚ) (2182323112749,2187061680485), powerIntervalFromScaled (238639860291526213/500000000000000000:ℚ) (3404818594018,3410049637641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (3111040844173787/500000000000000000:ℚ) (6117872412,6182714786), powerIntervalFromScaled (19793746436232871/125000000000000000:ℚ) (682569301230,685185217538)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (50880631291/51394944000:ℚ) (9781165482938,9782149270731)⟩,⟨powerIntervalFromScaled (202889398391984377/1000000000000000000:ℚ) (979353376262,982601092641), powerIntervalFromScaled (14728732840481949/62500000000000000:ℚ) (1218029147881,1221688636634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8080964598117,8088794944928)⟩,⟨powerIntervalFromScaled (372224830972284377/1000000000000000000:ℚ) (2370424052251,2375291202248), powerIntervalFromScaled (25688507204388199/62500000000000000:ℚ) (2738663605635,2743722253610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13239431252330,13256406401221)⟩,⟨powerIntervalFromScaled (6146339325099301/62500000000000000:ℚ) (341034920800,342680567365), powerIntervalFromScaled (144536314657015623/1000000000000000000:ℚ) (597592062580,599995965636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (50880631291/51394944000:ℚ) (9781165482938,9782149270731), powerIntervalFromScaled (100510561/100774400:ℚ) (9942491927035,9942752577709)⟩,⟨powerIntervalFromScaled (50657159624034061/250000000000000000:ℚ) (977520471273,980764727332), powerIntervalFromScaled (59465850725005489/250000000000000000:ℚ) (1234655292704,1238340810514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8080964598117,8088794944928), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758)⟩,⟨powerIntervalFromScaled (91616656797809061/250000000000000000:ℚ) (2317199334585,2322032336783), powerIntervalFromScaled (101970872845530489/250000000000000000:ℚ) (2708312309669,2713357982104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13239431252330,13256406401221), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960)⟩,⟨powerIntervalFromScaled (26990793509794511/250000000000000000:ℚ) (390705025508,392514298834), powerIntervalFromScaled (39259557932240939/250000000000000000:ℚ) (674348774893,676944873791)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9942491927035,9942752577709), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104778017783,10105258965451)⟩,⟨powerIntervalFromScaled (20443305873826097/100000000000000000:ℚ) (990225918391,993494060542), powerIntervalFromScaled (24222386382858127/100000000000000000:ℚ) (1267761160076,1271497559383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8516817662898,8523034975676)⟩,⟨powerIntervalFromScaled (36265545771576097/100000000000000000:ℚ) (2282180681838,2286990268537), powerIntervalFromScaled (40674004410548127/100000000000000000:ℚ) (2697260150450,2702300977810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478)⟩,⟨powerIntervalFromScaled (11560548186851873/100000000000000000:ℚ) (431633055792,433570307089), powerIntervalFromScaled (16761107386443903/100000000000000000:ℚ) (741486130748,744240038880)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104778017783,10105258965451), powerIntervalFromScaled (34553345559/34263296000:ℚ) (10186324661888,10187183373080)⟩,⟨powerIntervalFromScaled (216599269706737423/1000000000000000000:ℚ) (1077219023813,1080644610010), powerIntervalFromScaled (237117820451015583/1000000000000000000:ℚ) (1229022169459,1232698904340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8516817662898,8523034975676), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8627734508127,8633524998896)⟩,⟨powerIntervalFromScaled (371965107125137423/1000000000000000000:ℚ) (2368015201463,2372880843100), powerIntervalFromScaled (395913855939515583/1000000000000000000:ℚ) (2593323700594,2598315768733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13948851745850,13970065791013)⟩,⟨powerIntervalFromScaled (132940107676584417/1000000000000000000:ℚ) (529052730947,531273136087), powerIntervalFromScaled (161688972086562577/1000000000000000000:ℚ) (703634701188,706300758838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (34553345559/34263296000:ℚ) (10186324661888,10187183373080), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10268227586766,10269468726385)⟩,⟨powerIntervalFromScaled (6857122076335161/31250000000000000:ℚ) (1097771336064,1101232622822), powerIntervalFromScaled (240676418266621379/1000000000000000000:ℚ) (1255981091464,1259699528686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8627734508127,8633524998896), powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882)⟩,⟨powerIntervalFromScaled (2905436740570509/7812500000000000:ℚ) (2367373484256,2372238723477), powerIntervalFromScaled (396535433642721379/1000000000000000000:ℚ) (2599256417446,2604251426369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13948851745850,13970065791013), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635)⟩,⟨powerIntervalFromScaled (135576290129578621/1000000000000000000:ℚ) (544403133245,546665683317), powerIntervalFromScaled (5160943311946089/31250000000000000:ℚ) (725681783057,728399354327)⟩⟩]))

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (49/128:ℚ) (1209398547942,1221067245673)⟩ ![
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10268227586766,10269468726385), powerIntervalFromScaled (69486445937/68526592000:ℚ) (10309312731907,10310746840220)⟩,⟨powerIntervalFromScaled (28368694287909929/125000000000000000:ℚ) (1153010174759,1156564720644), powerIntervalFromScaled (238565773550698537/1000000000000000000:ℚ) (1239969317163,1243663086751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8795578712229,8800711066590)⟩,⟨powerIntervalFromScaled (47244141458284929/125000000000000000:ℚ) (2423746749253,2428646401124), powerIntervalFromScaled (391445068908798537/1000000000000000000:ℚ) (2550796252073,2555766670653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14165606062923,14188148706071)⟩,⟨powerIntervalFromScaled (143926749522401463/1000000000000000000:ℚ) (593924514313,596318894938), powerIntervalFromScaled (20098829035227571/125000000000000000:ℚ) (697947451993,700600062363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1209398547942,1221067245673), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (69486445937/68526592000:ℚ) (10309312731907,10310746840220), powerIntervalFromScaled (20883909263/20557977600:ℚ) (10350487040044,10352115289442)⟩,⟨powerIntervalFromScaled (114430567954335699/500000000000000000:ℚ) (1167183648868,1170761507329), powerIntervalFromScaled (60171591782095477/250000000000000000:ℚ) (1256056717898,1259775270936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8795578712229,8800711066590), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8851918954590,8856827127695)⟩,⟨powerIntervalFromScaled (189194976041685699/500000000000000000:ℚ) (2427828188603,2432730258857), powerIntervalFromScaled (98014942274045477/250000000000000000:ℚ) (2556632993987,2561606443362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14165606062923,14188148706071), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880)⟩,⟨powerIntervalFromScaled (36235741493304523/250000000000000000:ℚ) (600042678954,602452926864), powerIntervalFromScaled (81026299567564301/500000000000000000:ℚ) (705940877149,708612368923)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (51/128:ℚ) (1320664348575,1332873250364)⟩ ![
    ⟨⟨powerIntervalFromScaled (20883909263/20557977600:ℚ) (10350487040044,10352115289442), powerIntervalFromScaled (209218847449/205579776000:ℚ) (10391750542015,10393574106941)⟩,⟨powerIntervalFromScaled (230913638302222993/1000000000000000000:ℚ) (1182462274382,1186064988131), powerIntervalFromScaled (60737019891474479/250000000000000000:ℚ) (1273286146767,1277030916596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8851918954590,8856827127695), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8908455474168,8913137053073)⟩,⟨powerIntervalFromScaled (378957343689022993/1000000000000000000:ℚ) (2433132835044,2438038033854), powerIntervalFromScaled (98201222027824479/250000000000000000:ℚ) (2563713701631,2568690802248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14311118422050,14334561547803)⟩,⟨powerIntervalFromScaled (36457334971425521/250000000000000000:ℚ) (605395143488,607819199742), powerIntervalFromScaled (163185105783977007/1000000000000000000:ℚ) (713138534554,715826917383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1320664348575,1332873250364), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (209218847449/205579776000:ℚ) (10391750542015,10393574106941), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10433103268615,10435123325558)⟩,⟨powerIntervalFromScaled (9324306614746167/40000000000000000:ℚ) (1198863101042,1202492182213), powerIntervalFromScaled (245351473380259891/1000000000000000000:ℚ) (1291675315211,1295447699576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8908455474168,8913137053073), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8965188384596,8969640949348)⟩,⟨powerIntervalFromScaled (15186236119586167/40000000000000000:ℚ) (2439668774457,2444577805341), powerIntervalFromScaled (393680980164959891/1000000000000000000:ℚ) (2572046866088,2577028228082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14311118422050,14334561547803), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406)⟩,⟨powerIntervalFromScaled (146585314623240109/1000000000000000000:ℚ) (609971934692,612407744557), powerIntervalFromScaled (6567502184645833/40000000000000000:ℚ) (719528671596,722231963455)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (53/128:ℚ) (1437291906025,1450021096577)⟩ ![
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10433103268615,10435123325558), powerIntervalFromScaled (209978357087/205579776000:ℚ) (10474545250591,10476762978087)⟩,⟨powerIntervalFromScaled (235443811358003551/1000000000000000000:ℚ) (1216403939718,1220060866819), powerIntervalFromScaled (247897102178391713/1000000000000000000:ℚ) (1311242662885,1315044020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8965188384596,8969640949348), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9022117799248,9026338922895)⟩,⟨powerIntervalFromScaled (380486216877203551/1000000000000000000:ℚ) (2447444596136,2452358153535), powerIntervalFromScaled (394688590580291713/1000000000000000000:ℚ) (2581641474395,2586627695174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14457439202322,14481794668072)⟩,⟨powerIntervalFromScaled (147210342447008287/1000000000000000000:ℚ) (613764102629,616209613944), powerIntervalFromScaled (165059357640496449/1000000000000000000:ℚ) (725100509500,727816735016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1437291906025,1450021096577), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (209978357087/205579776000:ℚ) (10474545250591,10476762978087), powerIntervalFromScaled (105179055953/102789888000:ℚ) (10516076518648,10518493097273)⟩,⟨powerIntervalFromScaled (9516906448929329/40000000000000000:ℚ) (1235103355332,1238789570165), powerIntervalFromScaled (62646377741540949/250000000000000000:ℚ) (1332007349414,1335838998339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9022117799248,9026338922895), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9079243831235,9083231079841)⟩,⟨powerIntervalFromScaled (15257954518657329/40000000000000000:ℚ) (2456469401323,2461388168148), powerIntervalFromScaled (98957064025115949/250000000000000000:ℚ) (2592507016486,2597498678289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14457439202322,14481794668072), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012)⟩,⟨powerIntervalFromScaled (36925971051734051/250000000000000000:ℚ) (616763719122,619216880593), powerIntervalFromScaled (6631997446026671/40000000000000000:ℚ) (729844240170,732571428884)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (55/128:ℚ) (1559322636948,1572549976539)⟩ ![
    ⟨⟨powerIntervalFromScaled (105179055953/102789888000:ℚ) (10516076518648,10518493097273), powerIntervalFromScaled (2809838223/2741063680:ℚ) (10557697103442,10560313715817)⟩,⟨powerIntervalFromScaled (240544790939879989/1000000000000000000:ℚ) (1254980658590,1258697563122), powerIntervalFromScaled (253417236439526491/1000000000000000000:ℚ) (1353989245145,1357852457457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9079243831235,9083231079841), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9136566593408,9140317526067)⟩,⟨powerIntervalFromScaled (382544409914879989/1000000000000000000:ℚ) (2466752810852,2471677456001), powerIntervalFromScaled (397100505180826491/1000000000000000000:ℚ) (2604653491314,2609651158740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14604569117513,14629848829258)⟩,⟨powerIntervalFromScaled (148065409050273509/1000000000000000000:ℚ) (618963878463,621422637918), powerIntervalFromScaled (166408720404220011/1000000000000000000:ℚ) (733751024926,736487209499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1559322636948,1572549976539), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (2809838223/2741063680:ℚ) (10557697103442,10560313715817), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10599407035588,10602224866370)⟩,⟨powerIntervalFromScaled (60827691952247253/250000000000000000:ℚ) (1276055896617,1279804849818), powerIntervalFromScaled (51278561452321381/200000000000000000:ℚ) (1377208920996,1381104921086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9136566593408,9140317526067), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208)⟩,⟨powerIntervalFromScaled (95943354431297253/250000000000000000:ℚ) (2478304971904,2483236147753), powerIntervalFromScaled (79701171653001381/200000000000000000:ℚ) (2618091412157,2623095629670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14604569117513,14629848829258), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667)⟩,⟨powerIntervalFromScaled (29658878829098619/200000000000000000:ℚ) (620358700339,622821002926), powerIntervalFromScaled (41721287330177747/250000000000000000:ℚ) (736812995124,739556209491)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (57/128:ℚ) (1686796725445,1700497901760)⟩ ![
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10599407035588,10602224866370), powerIntervalFromScaled (12441022139/12092928000:ℚ) (10641206345655,10644226581535)⟩,⟨powerIntervalFromScaled (61555287686062313/250000000000000000:ℚ) (1298349842608,1302132157245), powerIntervalFromScaled (810977326014917/3125000000000000:ℚ) (1401687637478,1405617598489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9251802758432,9255073708655)⟩,⟨powerIntervalFromScaled (96284109508062313/250000000000000000:ℚ) (2491136563905,2496074903763), powerIntervalFromScaled (625070043824021/1562500000000000:ℚ) (2632831811133,2637843100535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14752508878724,14778724790921)⟩,⟨powerIntervalFromScaled (231859881904729/1562500000000000:ℚ) (620943334952,623407121297), powerIntervalFromScaled (41807167548587687/250000000000000000:ℚ) (739023254606,741771532078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1686796725445,1700497901760), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441022139/12092928000:ℚ) (10641206345655,10644226581535), powerIntervalFromScaled (35312855197/34263296000:ℚ) (10683095064167,10686318893872)⟩,⟨powerIntervalFromScaled (49855298108901441/200000000000000000:ℚ) (1321883984571,1325700923969), powerIntervalFromScaled (32847195125114891/125000000000000000:ℚ) (1427447333002,1431412373598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9251802758432,9255073708655), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9309716385700,9312743655556)⟩,⟨powerIntervalFromScaled (77326802875221441/200000000000000000:ℚ) (2505258803573,2510204919116), powerIntervalFromScaled (50214739965402391/125000000000000000:ℚ) (2648886242946,2653905100835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14752508878724,14778724790921), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527)⟩,⟨powerIntervalFromScaled (18544086538247609/125000000000000000:ℚ) (620713970341,623177174670), powerIntervalFromScaled (33487747684198559/200000000000000000:ℚ) (740375883979,743127255298)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (59/128:ℚ) (1819753202665,1833901779698)⟩ ![
    ⟨⟨powerIntervalFromScaled (35312855197/34263296000:ℚ) (10683095064167,10686318893872), powerIntervalFromScaled (212256886001/205579776000:ℚ) (10725073221604,10728501835892)⟩,⟨powerIntervalFromScaled (126238665076698649/500000000000000000:ℚ) (1346680513298,1350533288062), powerIntervalFromScaled (133093881689031881/500000000000000000:ℚ) (1454510611536,1458511792644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9309716385700,9312743655556), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9367827191991,9370608312817)⟩,⟨powerIntervalFromScaled (194133341230448649/500000000000000000:ℚ) (2520683449143,2525637927817), powerIntervalFromScaled (201762815612381881/500000000000000000:ℚ) (2666266787877,2671293683071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14901259194406,14928423309821)⟩,⟨powerIntervalFromScaled (74090498756668119/500000000000000000:ℚ) (619667841958,622128390184), powerIntervalFromScaled (83757408619751351/500000000000000000:ℚ) (740865946731,743618438093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1819753202665,1833901779698), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (212256886001/205579776000:ℚ) (10725073221604,10728501835892), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10767140848402,10770775440058)⟩,⟨powerIntervalFromScaled (51164840981105877/200000000000000000:ℚ) (1372762309619,1376652074324), powerIntervalFromScaled (269743850486581279/1000000000000000000:ℚ) (1482900729721,1486939051239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9367827191991,9370608312817), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105)⟩,⟨powerIntervalFromScaled (78006994080165877/200000000000000000:ℚ) (2537422803777,2542386206176), powerIntervalFromScaled (405468453447881279/1000000000000000000:ℚ) (2684986054048,2690021424988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14901259194406,14928423309821), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965)⟩,⟨powerIntervalFromScaled (147874746793618721/1000000000000000000:ℚ) (617803244530,620259052317), powerIntervalFromScaled (33491275497034123/200000000000000000:ℚ) (740489497200,743241128225)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (61/128:ℚ) (1958230018679,1972797482950)⟩ ![
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10767140848402,10770775440058), powerIntervalFromScaled (71005465213/68526592000:ℚ) (10809297974952,10813139738789)⟩,⟨powerIntervalFromScaled (5186352855228753/20000000000000000:ℚ) (1400152931059,1404080780905), powerIntervalFromScaled (5468926290291771/20000000000000000:ℚ) (1512641583512,1516717980991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9484640787685,9486922176847)⟩,⟨powerIntervalFromScaled (7838787979112753/20000000000000000:ℚ) (2555489718214,2560462575428), powerIntervalFromScaled (8150937409337771/20000000000000000:ℚ) (2705057178979,2710101431112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965), powerIntervalFromScaled (41295891653/34263296000:ℚ) (15050820770378,15078945139948)⟩,⟨powerIntervalFromScaled (2948669074592229/20000000000000000:ℚ) (615119546295,617568517091), powerIntervalFromScaled (3345257947089247/20000000000000000:ℚ) (739243590421,741992372104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (1958230018679,1972797482950), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (71005465213/68526592000:ℚ) (10809297974952,10813139738789), powerIntervalFromScaled (106698075229/102789888000:ℚ) (10851544631603,10855594764457)⟩,⟨powerIntervalFromScaled (262958164530712151/1000000000000000000:ℚ) (1428876597979,1432843565417), powerIntervalFromScaled (69323910253208471/250000000000000000:ℚ) (1543757694422,1547873035728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9484640787685,9486922176847), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9543343799480,9545371592230)⟩,⟨powerIntervalFromScaled (393980481753412151/1000000000000000000:ℚ) (2574897592631,2579880403575), powerIntervalFromScaled (102440339934883471/250000000000000000:ℚ) (2726493830457,2731547333594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (15050820770378,15078945139948), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588)⟩,⟨powerIntervalFromScaled (36714159632441529/250000000000000000:ℚ) (611617205717,614057228780), powerIntervalFromScaled (166933862182387849/1000000000000000000:ℚ) (737126293928,739870226553)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (63/128:ℚ) (2102264107618,2117219911950)⟩ ![
    ⟨⟨powerIntervalFromScaled (106698075229/102789888000:ℚ) (10851544631603,10855594764457), powerIntervalFromScaled (213775905277/205579776000:ℚ) (10893880848658,10898140549387)⟩,⟨powerIntervalFromScaled (133373142043017191/500000000000000000:ℚ) (1458958179293,1462965230620), powerIntervalFromScaled (5625846181807791/20000000000000000:ℚ) (1576274195458,1580429277403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9543343799480,9545371592230), powerIntervalFromScaled (100910883781/102789888000:ℚ) (9602244435085,9604016135208)⟩,⟨powerIntervalFromScaled (198079362751967191/500000000000000000:ℚ) (2595660377787,2600653606499), powerIntervalFromScaled (8242247846053791/20000000000000000:ℚ) (2749310206749,2754373292400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15201194309851,15230291032534)⟩,⟨powerIntervalFromScaled (2922876556640209/20000000000000000:ℚ) (607297790791,609726739196), powerIntervalFromScaled (83234382114332809/500000000000000000:ℚ) (734136701559,736873772588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2102264107618,2117219911950), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (213775905277/205579776000:ℚ) (10893880848658,10898140549387), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (135341254283037121/500000000000000000:ℚ) (1490423177829,1494471209757), powerIntervalFromScaled (71359197900533887/250000000000000000:ℚ) (1610216816811,1614412361767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100910883781/102789888000:ℚ) (9602244435085,9604016135208), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (199237315101187121/500000000000000000:ℚ) (2617792575455,2622796648375), powerIntervalFromScaled (103650108239858887/250000000000000000:ℚ) (2773521036182,2778593994871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15201194309851,15230291032534), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (36323638629291113/250000000000000000:ℚ) (602164001107,604579729751), powerIntervalFromScaled (82933551237212879/500000000000000000:ℚ) (730274949357,733003131295)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (107457584867/102789888000:ℚ) (11021427164634,11026322782318)⟩,⟨powerIntervalFromScaled (270485512948903791/1000000000000000000:ℚ) (1488843456951,1492889454186), powerIntervalFromScaled (149211301999390817/500000000000000000:ℚ) (1718022495393,1722339886081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9780133189268,9781121565702)⟩,⟨powerIntervalFromScaled (395005634610503791/1000000000000000000:ℚ) (2584662727673,2589650467906), powerIntervalFromScaled (212959494564490817/500000000000000000:ℚ) (2884495905446,2889610303209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142)⟩,⟨powerIntervalFromScaled (67807654429009183/500000000000000000:ℚ) (544631369738,546894541729), powerIntervalFromScaled (172767871333496209/1000000000000000000:ℚ) (774948002802,777777270040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (107457584867/102789888000:ℚ) (11021427164634,11026322782318), powerIntervalFromScaled (53918669843/51394944000:ℚ) (11106906397589,11112231991158)⟩,⟨powerIntervalFromScaled (55816955900939839/200000000000000000:ℚ) (1558287679084,1562420898025), powerIntervalFromScaled (153885795026652169/500000000000000000:ℚ) (1796978680846,1801379151234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9780133189268,9781121565702), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912)⟩,⟨powerIntervalFromScaled (80058208005859839/200000000000000000:ℚ) (2635192459077,2640204870083), powerIntervalFromScaled (215950493794952169/500000000000000000:ℚ) (2943696035189,2948830034286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142), powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675)⟩,⟨powerIntervalFromScaled (66456775868497831/500000000000000000:ℚ) (528898798077,531118777398), powerIntervalFromScaled (34183723129400161/200000000000000000:ℚ) (762895189561,765697555325)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (53918669843/51394944000:ℚ) (11106906397589,11112231991158), powerIntervalFromScaled (7214472967/6852659200:ℚ) (11192744595766,11198505008975)⟩,⟨powerIntervalFromScaled (288284307011857473/1000000000000000000:ℚ) (1633668462082,1637891366176), powerIntervalFromScaled (63544189275031577/200000000000000000:ℚ) (1882216265525,1886700875108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912), powerIntervalFromScaled (51441854993/51394944000:ℚ) (10020000191497,10020091608258)⟩,⟨powerIntervalFromScaled (406125647083557473/1000000000000000000:ℚ) (2691327459409,2696365659370), powerIntervalFromScaled (87688000592151577/200000000000000000:ℚ) (3008838205590,3013991813600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15733906002742,15766501930641)⟩,⟨powerIntervalFromScaled (25931384580908423/200000000000000000:ℚ) (510128510584,512296080760), powerIntervalFromScaled (168515385154742527/1000000000000000000:ℚ) (747320567814,750087768165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (7214472967/6852659200:ℚ) (11192744595766,11198505008975), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11278941999007,11285142091644)⟩,⟨powerIntervalFromScaled (2980878828367643/10000000000000000:ℚ) (1715216314793,1719530658874), powerIntervalFromScaled (328274163170405197/1000000000000000000:ℚ) (1973968509889,1978537541505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51441854993/51394944000:ℚ) (10020000191497,10020091608258), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772)⟩,⟨powerIntervalFromScaled (4124759529239643/10000000000000000:ℚ) (2752843819270,2757908364786), powerIntervalFromScaled (445548603597305197/1000000000000000000:ℚ) (3080159518210,3085332291296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15733906002742,15766501930641), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167)⟩,⟨powerIntervalFromScaled (125841977527194803/1000000000000000000:ℚ) (488412719487,490518422227), powerIntervalFromScaled (1655544408155357/10000000000000000:ℚ) (728270660415,730994217336)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11278941999007,11285142091644), powerIntervalFromScaled (18226059827/17131648000:ℚ) (11452415376640,11459509471454)⟩,⟨powerIntervalFromScaled (74940651998639683/250000000000000000:ℚ) (1729270990740,1733600528143), powerIntervalFromScaled (359861425938986197/1000000000000000000:ℚ) (2256614371655,2261406380015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478)⟩,⟨powerIntervalFromScaled (101778727723039683/250000000000000000:ℚ) (2700881919854,2705924342034), powerIntervalFromScaled (473694145821786197/1000000000000000000:ℚ) (3367624002612,3372850691469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263)⟩,⟨powerIntervalFromScaled (101038575294313803/1000000000000000000:ℚ) (354744087041,356435869155), powerIntervalFromScaled (44426043596585317/250000000000000000:ℚ) (807409412144,810309812150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (18226059827/17131648000:ℚ) (11452415376640,11459509471454), powerIntervalFromScaled (550579343/513949440:ℚ) (11627328435674,11635336163319)⟩,⟨powerIntervalFromScaled (12893995295484661/40000000000000000:ℚ) (1922292770277,1926815021400), powerIntervalFromScaled (192660176763170487/500000000000000000:ℚ) (2492869550311,2497808850479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727)⟩,⟨powerIntervalFromScaled (16899748401852661/40000000000000000:ℚ) (2850768250293,2855870708569), powerIntervalFromScaled (246071011614320487/500000000000000000:ℚ) (3560348270938,3565591322325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709)⟩,⟨powerIntervalFromScaled (44642157992579513/500000000000000000:ℚ) (296262772370,297752078058), powerIntervalFromScaled (6765090870075339/40000000000000000:ℚ) (751276460788,754052636556)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11627328435674,11635336163319), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11981481165372,11991375557968)⟩,⟨powerIntervalFromScaled (164767632854502573/500000000000000000:ℚ) (1985024075477,1989602863086), powerIntervalFromScaled (461340211604217303/1000000000000000000:ℚ) (3240457902181,3245665239675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210)⟩,⟨powerIntervalFromScaled (207371047892402573/500000000000000000:ℚ) (2774901541412,2779975053960), powerIntervalFromScaled (560980305754717303/1000000000000000000:ℚ) (4308358386638,4313530709541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724)⟩,⟨powerIntervalFromScaled (27152020428282697/1000000000000000000:ℚ) (52317058363,52710124120), powerIntervalFromScaled (95260943683297427/500000000000000000:ℚ) (893619383806,896699837533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11981481165372,11991375557968), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12341415218196,12353276314673)⟩,⟨powerIntervalFromScaled (386888989053530427/1000000000000000000:ℚ) (2507665722900,2512613152351), powerIntervalFromScaled (132531518575409229/250000000000000000:ℚ) (3967572790942,3972802432264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291)⟩,⟨powerIntervalFromScaled (456462266891730427/1000000000000000000:ℚ) (3190670802235,3195868641172), powerIntervalFromScaled (153722409504309229/250000000000000000:ℚ) (4924447685482,4929420764329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496335019069573/1000000000000000000:ℚ) (708758317527,711436433536)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12341415218196,12353276314673), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12707145459474,12721054298849)⟩,⟨powerIntervalFromScaled (56805433846465951/125000000000000000:ℚ) (3170136637456,3175330237294), powerIntervalFromScaled (609202158132258589/1000000000000000000:ℚ) (4858240192026,4863240207586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542)⟩,⟨powerIntervalFromScaled (63460364300303451/125000000000000000:ℚ) (3725288582231,3730533795823), powerIntervalFromScaled (678401724343858589/1000000000000000000:ℚ) (5682511742252,5687089973048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15627644319596549/125000000000000000:ℚ) (483779215883,485871541385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12707145459474,12721054298849), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13078686593754,13094725206421)⟩,⟨powerIntervalFromScaled (266193361112779471/500000000000000000:ℚ) (3992241563039,3997468414082), powerIntervalFromScaled (698733672690209063/1000000000000000000:ℚ) (5932272777339,5936688356119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752)⟩,⟨powerIntervalFromScaled (284294195846229471/500000000000000000:ℚ) (4393732375054,4398884198969), powerIntervalFromScaled (751678280473909063/1000000000000000000:ℚ) (6598202039182,6602112363234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123055593190309063/1000000000000000000:ℚ) (472740191121,474800389537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13078686593754,13094725206421), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13456053168636,13474304567845)⟩,⟨powerIntervalFromScaled (620894500501038327/1000000000000000000:ℚ) (4994653894270,4999597024839), powerIntervalFromScaled (798875742983541889/1000000000000000000:ℚ) (7210231427616,7213592643509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823)⟩,⟨powerIntervalFromScaled (639350864503238327/1000000000000000000:ℚ) (5212375814872,5217217218317), powerIntervalFromScaled (834871003349441889/1000000000000000000:ℚ) (7688279066838,7691159568200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (192656778947441889/1000000000000000000:ℚ) (908242418459,911352202005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13456053168636,13474304567845), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (454887341568312769/500000000000000000:ℚ) (8713290214579,8715000457136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (464061421126312769/500000000000000000:ℚ) (8970433572741,8971822462408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (136135430843112769/500000000000000000:ℚ) (1503179452367,1507243827160)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T39Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T39Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T39Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T39Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T39Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T39Pack4Fast.wy smallRowParametersB9T39Pack4Fast.wz smallRowParametersB9T39Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T40Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9766245273129/8000000000000:ℚ),(3019781273129/8000000000000:ℚ),(-198019/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8245819532795,8253051990569), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5892610802284,5906793838949)⟩,⟨powerIntervalFromScaled (294630540114087231/500000000000000000:ℚ) (4628342133216,4633425589191), powerIntervalFromScaled (1112360241771361673/1000000000000000000:ℚ) (11675248162735,11677828830460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (7344457243/12848736000:ℚ) (2921584570018,2937970759975)⟩,⟨powerIntervalFromScaled (146079228500787231/500000000000000000:ℚ) (1665745418964,1670004968294), powerIntervalFromScaled (726595390833761673/1000000000000000000:ℚ) (6279946499317,6284110859665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (298356143/535364000:ℚ) (2763050382349,2779252121557)⟩,⟨powerIntervalFromScaled (138152519117337231/500000000000000000:ℚ) (1535731168485,1539836550444), powerIntervalFromScaled (726595390833761673/1000000000000000000:ℚ) (6279946499317,6284110859665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5892610802284,5906793838949), powerIntervalFromScaled (527248807/803046000:ℚ) (3962829630308,3979537942119)⟩,⟨powerIntervalFromScaled (682214744393190937/1000000000000000000:ℚ) (5729094525922,5733643586301), powerIntervalFromScaled (139938810404784049/125000000000000000:ℚ) (11784568743640,11787330333030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7344457243/12848736000:ℚ) (2921584570018,2937970759975), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1778625840607,1792640913056)⟩,⟨powerIntervalFromScaled (463794365423090937/1000000000000000000:ℚ) (3265597600152,3270809318607), powerIntervalFromScaled (102828521917609049/125000000000000000:ℚ) (7524605813846,7527655802095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2763050382349,2779252121557), powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187)⟩,⟨powerIntervalFromScaled (440159331923590937/1000000000000000000:ℚ) (3026040350039,3031198798881), powerIntervalFromScaled (100844538937384049/125000000000000000:ℚ) (7314067765387,7317328301567)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (3962829630308,3979537942119), powerIntervalFromScaled (846107177/1606092000:ℚ) (2441411084940,2457108659556)⟩,⟨powerIntervalFromScaled (192811729413790771/250000000000000000:ℚ) (6849889997798,6853583887421), powerIntervalFromScaled (562330486353047427/500000000000000000:ℚ) (11863511959649,11866405099320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1778625840607,1792640913056), powerIntervalFromScaled (85843723/251936000:ℚ) (936095790824,946228684349)⟩,⟨powerIntervalFromScaled (155178847060890771/250000000000000000:ℚ) (4992555288533,4997499334794), powerIntervalFromScaled (452985634899897427/500000000000000000:ℚ) (8660280753559,8662055909882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187), powerIntervalFromScaled (31885837/107072800:ℚ) (696018937294,704501414535)⟩,⟨powerIntervalFromScaled (149176925722640771/250000000000000000:ℚ) (4713784249008,4718838551432), powerIntervalFromScaled (441125387056447427/500000000000000000:ℚ) (8331980300031,8334147085779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2441411084940,2457108659556), powerIntervalFromScaled (31885837/80304600:ℚ) (1310648626141,1322810710430)⟩,⟨powerIntervalFromScaled (427941485711879513/500000000000000000:ℚ) (7971744571691,7974319864848), powerIntervalFromScaled (1127973074774896209/1000000000000000000:ℚ) (11914364550399,11917342828311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/251936000:ℚ) (936095790824,946228684349), powerIntervalFromScaled (723704047/3212184000:ℚ) (376767376196,382424480047)⟩,⟨powerIntervalFromScaled (381247423214629513/500000000000000000:ℚ) (6736957591000,6740750252707), powerIntervalFromScaled (976885077254196209/1000000000000000000:ℚ) (9665087563459,9665556711980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (696018937294,704501414535), powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324)⟩,⟨powerIntervalFromScaled (372292564870829513/500000000000000000:ℚ) (6507703600069,6511688432249), powerIntervalFromScaled (952712350272796209/1000000000000000000:ℚ) (9318699534815,9319636524299)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1310648626141,1322810710430), powerIntervalFromScaled (429326303/1606092000:ℚ) (548829656941,556118573901)⟩,⟨powerIntervalFromScaled (233859522306541113/250000000000000000:ℚ) (9073605900820,9074862889738), powerIntervalFromScaled (141204604089715071/125000000000000000:ℚ) (11939934808658,11942956014016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (376767376196,382424480047), powerIntervalFromScaled (1411602503/12848736000:ℚ) (77602270942,79335198090)⟩,⟨powerIntervalFromScaled (222078837656566113/250000000000000000:ℚ) (8415537415256,8417606244144), powerIntervalFromScaled (129449776209927571/125000000000000000:ℚ) (10521954591374,10522718525243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324), powerIntervalFromScaled (20502227/535364000:ℚ) (7637199259,7890465098)⟩,⟨powerIntervalFromScaled (220329710864491113/250000000000000000:ℚ) (8319163441753,8321345147942), powerIntervalFromScaled (127184811713390071/125000000000000000:ℚ) (10255239357712,10255608184765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (548829656941,556118573901), powerIntervalFromScaled (110467933/803046000:ℚ) (127259663415,129809301265)⟩,⟨powerIntervalFromScaled (1008797081886078621/1000000000000000000:ℚ) (10128212977144,10128397098991), powerIntervalFromScaled (1129887531925015623/1000000000000000000:ℚ) (11943789284012,11946816967070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411602503/12848736000:ℚ) (77602270942,79335198090), powerIntervalFromScaled (11935197/2141456000:ℚ) (110018306,115878739)⟩,⟨powerIntervalFromScaled (996059527670678621/1000000000000000000:ℚ) (9942653927235,9942735405670), powerIntervalFromScaled (1082209194343915623/1000000000000000000:ℚ) (11217787997742,11219627616722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (7637199259,7890465098), powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313)⟩,⟨powerIntervalFromScaled (990761839113278621/1000000000000000000:ℚ) (9865719305027,9865909353978), powerIntervalFromScaled (1075064721044715623/1000000000000000000:ℚ) (11110230513693,11111899730191)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (127259663415,129809301265), powerIntervalFromScaled (12240313/100380750:ℚ) (97614108397,99689902432)⟩,⟨powerIntervalFromScaled (531780524047273787/500000000000000000:ℚ) (10937729060141,10939128097349), powerIntervalFromScaled (570335465063362769/500000000000000000:ℚ) (12109950328735,12113258939176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (110018306,115878739), powerIntervalFromScaled (379754819/1606092000:ℚ) (418998361403,425084232182)⟩,⟨powerIntervalFromScaled (515510807559773787/500000000000000000:ℚ) (10454387052212,10455049969251), powerIntervalFromScaled (563839499084812769/500000000000000000:ℚ) (11909846675614,11912817377050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (486290951777573787/500000000000000000:ℚ) (9603134837463,9603688976805), powerIntervalFromScaled (561253105168962769/500000000000000000:ℚ) (11830465182452,11833303161608)⟩⟩])

private theorem firstLRChecked : firstLR.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (97614108397,99689902432), powerIntervalFromScaled (80847089/321218400:ℚ) (480729462845,487407379405)⟩,⟨powerIntervalFromScaled (2157898524119/2000000000000:ℚ) (11168670719058,11170432338208), powerIntervalFromScaled (564898911112632093/500000000000000000:ℚ) (11942409961640,11945435326451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (418998361403,425084232182), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1004792368123,1015341983908)⟩,⟨powerIntervalFromScaled (2565389504023/2500000000000:ℚ) (10382698948943,10383255371111), powerIntervalFromScaled (548829698462332093/500000000000000000:ℚ) (11451489077426,11453704008923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432)⟩,⟨powerIntervalFromScaled (579147559973/625000000000:ℚ) (8949510161160,8950925595048), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (480729462845,487407379405), powerIntervalFromScaled (306312941/803046000:ℚ) (1199871749598,1211492079028)⟩,⟨powerIntervalFromScaled (127270719984692129/125000000000000000:ℚ) (10265316548575,10265700125195), powerIntervalFromScaled (566888507688876213/500000000000000000:ℚ) (12003639479011,12006767972059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1004792368123,1015341983908), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1875645470808,1889968704675)⟩,⟨powerIntervalFromScaled (118789762164104629/125000000000000000:ℚ) (9284606885846,9285588942232), powerIntervalFromScaled (540685362424976213/500000000000000000:ℚ) (11205148375858,11206967893284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432), powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167)⟩,⟨powerIntervalFromScaled (100002232407954629/125000000000000000:ℚ) (7225251380025,7228598163542), powerIntervalFromScaled (491131701681376213/500000000000000000:ℚ) (9742694588023,9743056473267)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1199871749598,1211492079028), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1695152585238,1708883248930)⟩,⟨powerIntervalFromScaled (1010216000572084377/1000000000000000000:ℚ) (10148940747403,10149154854185), powerIntervalFromScaled (273998194058505489/250000000000000000:ℚ) (11426207247951,11428381246740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1875645470808,1889968704675), powerIntervalFromScaled (4497381843/8565824000:ℚ) (2423367916623,2439031716182)⟩,⟨powerIntervalFromScaled (937201153846884377/1000000000000000000:ℚ) (9098526956638,9099751834158), powerIntervalFromScaled (257103851028255489/250000000000000000:ℚ) (10415970535112,10416576295571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167), powerIntervalFromScaled (144618763/214145600:ℚ) (4216324921160,4232908848830)⟩,⟨powerIntervalFromScaled (757813440582084377/1000000000000000000:ℚ) (6676793149330,6680637334052), powerIntervalFromScaled (219588331246780489/250000000000000000:ℚ) (8278419801297,8280648751344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1695152585238,1708883248930), powerIntervalFromScaled (821016319/1606092000:ℚ) (2284962175931,2300346199031)⟩,⟨powerIntervalFromScaled (98492433538026097/100000000000000000:ℚ) (9781162610747,9781471001532), powerIntervalFromScaled (1089793625931621379/1000000000000000000:ℚ) (11332322585631,11334345280980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4497381843/8565824000:ℚ) (2423367916623,2439031716182), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3048393757369,3064899195285)⟩,⟨powerIntervalFromScaled (90846903575486097/100000000000000000:ℚ) (8695081535445,8696814127685), powerIntervalFromScaled (1016972092793121379/1000000000000000000:ℚ) (10247816122715,10248174093737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4216324921160,4232908848830), powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353)⟩,⟨powerIntervalFromScaled (69749536054806097/100000000000000000:ℚ) (5916965063879,5921391048804), powerIntervalFromScaled (837676392339421379/1000000000000000000:ℚ) (7725939236442,7728780034180)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2284962175931,2300346199031), powerIntervalFromScaled (74016923/128487360:ℚ) (2971908034842,2988344485521)⟩,⟨powerIntervalFromScaled (119898723721647429/125000000000000000:ℚ) (9411130234483,9411944149219), powerIntervalFromScaled (216733260002541381/200000000000000000:ℚ) (11239763924405,11241638541474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3048393757369,3064899195285), powerIntervalFromScaled (968151347/1511616000:ℚ) (3752354857375,3769110628892)⟩,⟨powerIntervalFromScaled (110139146929509929/125000000000000000:ℚ) (8316335719174,8318520713407), powerIntervalFromScaled (201464628373781381/200000000000000000:ℚ) (10106695475787,10106848534396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353), powerIntervalFromScaled (862020773/1070728000:ℚ) (6206472821263,6219943965187)⟩,⟨powerIntervalFromScaled (79503730225822429/125000000000000000:ℚ) (5172984630198,5177845414390), powerIntervalFromScaled (159250653140401381/200000000000000000:ℚ) (7175780377596,7179174528424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (2971908034842,2988344485521), powerIntervalFromScaled (257351689/401523000:ℚ) (3758343838290,3775098987101)⟩,⟨powerIntervalFromScaled (233283477546912313/250000000000000000:ℚ) (9041068471501,9042367239055), powerIntervalFromScaled (269408518245933887/250000000000000000:ℚ) (11148873891644,11150604160005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3752354857375,3769110628892), powerIntervalFromScaled (747574441/1070728000:ℚ) (4536758137571,4553086215742)⟩,⟨powerIntervalFromScaled (213833796830887313/250000000000000000:ℚ) (7964313841254,7966897320486), powerIntervalFromScaled (249897347682608887/250000000000000000:ℚ) (9994019539872,9994028058932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6206472821263,6219943965187), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (143398421836087313/250000000000000000:ℚ) (4450184787967,4455321756351), powerIntervalFromScaled (188544398585408887/250000000000000000:ℚ) (6630182913807,6634066483882)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3758343838290,3775098987101), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4646419149988,4662635681549)⟩,⟨powerIntervalFromScaled (906854223025803791/1000000000000000000:ℚ) (8672577732202,8674337871053), powerIntervalFromScaled (1071714238918005197/1000000000000000000:ℚ) (11059901877049,11061491868500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4536758137571,4553086215742), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5403005259751,5418145755904)⟩,⟨powerIntervalFromScaled (831303215590303791/1000000000000000000:ℚ) (7640467709369,7643398237893), powerIntervalFromScaled (993872808989905197/1000000000000000000:ℚ) (9910875039585,9911001467599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8622057744965,8627870238113)⟩,⟨powerIntervalFromScaled (510330767369403791/1000000000000000000:ℚ) (3753623643530,3758868168101), powerIntervalFromScaled (711524606070305197/1000000000000000000:ℚ) (6091114142841,6095418448218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4646419149988,4662635681549), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5638115445167,5652820218333)⟩,⟨powerIntervalFromScaled (220107883326664683/250000000000000000:ℚ) (8306965999760,8309161879212), powerIntervalFromScaled (532959988095770487/500000000000000000:ℚ) (10973033190214,10974487207832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5403005259751,5418145755904), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6352407867343,6365523262711)⟩,⟨powerIntervalFromScaled (202290307217214683/250000000000000000:ℚ) (7345848113554,7349077414703), powerIntervalFromScaled (495130682607620487/500000000000000000:ℚ) (9858460963648,9858661211641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8622057744965,8627870238113), powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333)⟩,⟨powerIntervalFromScaled (111590345876664683/250000000000000000:ℚ) (3088347529479,3093522351138), powerIntervalFromScaled (334178058346920487/500000000000000000:ℚ) (5560359492762,5565011621829)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5638115445167,5652820218333), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6735273108437,6747383801654)⟩,⟨powerIntervalFromScaled (426967220670202573/500000000000000000:ℚ) (7945322505061,7947926861267), powerIntervalFromScaled (1060261510654917303/1000000000000000000:ℚ) (10888407295902,10889729795333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6352407867343,6365523262711), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7386199644314,7396378514361)⟩,⟨powerIntervalFromScaled (394517485034852573/500000000000000000:ℚ) (7081222467270,7084705801296), powerIntervalFromScaled (988832268437317303/1000000000000000000:ℚ) (9837744084210,9837973400634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523)⟩,⟨powerIntervalFromScaled (190535153826752573/500000000000000000:ℚ) (2452919203794,2457835926973), powerIntervalFromScaled (624723840696217303/1000000000000000000:ℚ) (5039587215637,5044510439812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6735273108437,6747383801654), powerIntervalFromScaled (144618763/160609200:ℚ) (7939612227737,7947943106978)⟩,⟨powerIntervalFromScaled (827422309823030427/1000000000000000000:ℚ) (7588566603174,7591550955987), powerIntervalFromScaled (263686719998784229/250000000000000000:ℚ) (10806129826770,10807325358895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7386199644314,7396378514361), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8505546032257,8511806354994)⟩,⟨powerIntervalFromScaled (771035985021430427/1000000000000000000:ℚ) (6847161312951,6850857620543), powerIntervalFromScaled (247413556601859229/250000000000000000:ℚ) (9849657916172,9849870523543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523), powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731)⟩,⟨powerIntervalFromScaled (315110283547730427/1000000000000000000:ℚ) (1859730674272,1864193633088), powerIntervalFromScaled (145347404183934229/250000000000000000:ℚ) (4538559988005,4543671656605)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7939612227737,7947943106978), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9252748975127,9256015957157)⟩,⟨powerIntervalFromScaled (100118413117615951/125000000000000000:ℚ) (7237481733681,7240816732457), powerIntervalFromScaled (1049382457178158589/1000000000000000000:ℚ) (10726280828713,10727353997040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8505546032257,8511806354994), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9711552183484,9712844301815)⟩,⟨powerIntervalFromScaled (94408058809390951/125000000000000000:ℚ) (6644105545629,6647977399882), powerIntervalFromScaled (992789076726158589/1000000000000000000:ℚ) (9895137327028,9895285961564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438)⟩,⟨powerIntervalFromScaled (31069282326603451/125000000000000000:ℚ) (1316308947663,1320117739194), powerIntervalFromScaled (537827573569058589/1000000000000000000:ℚ) (4051809602653,4057028823183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9252748975127,9256015957157), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10673033897537,10676208757573)⟩,⟨powerIntervalFromScaled (387119183555179471/500000000000000000:ℚ) (6888624907149,6892284306016), powerIntervalFromScaled (1044173321124909063/1000000000000000000:ℚ) (10648920611921,10649876040490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9711552183484,9712844301815), powerIntervalFromScaled (4473511449/4282912000:ℚ) (11000478851496,11005269558661)⟩,⟨powerIntervalFromScaled (370666143500779471/500000000000000000:ℚ) (6466333239007,6470351536474), powerIntervalFromScaled (998293000289209063/1000000000000000000:ℚ) (9975145177009,9975180548846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438), powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019)⟩,⟨powerIntervalFromScaled (90731941132879471/500000000000000000:ℚ) (832411810768,835365723884), powerIntervalFromScaled (494075938841609063/1000000000000000000:ℚ) (3580745693966,3585989592731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10673033897537,10676208757573), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12200352448007,12211436946132)⟩,⟨powerIntervalFromScaled (747181262672338327/1000000000000000000:ℚ) (6540781068469,6544738874151), powerIntervalFromScaled (1039441012605241889/1000000000000000000:ℚ) (10578793587727,10579642979086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (11000478851496,11005269558661), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12375650770359,12387701464757)⟩,⟨powerIntervalFromScaled (729554810809838327/1000000000000000000:ℚ) (6317238857205,6321374616138), powerIntervalFromScaled (1006696517209341889/1000000000000000000:ℚ) (10097551949108,10097691827689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019), powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267)⟩,⟨powerIntervalFromScaled (113893981758838327/1000000000000000000:ℚ) (422356529754,424265280245), powerIntervalFromScaled (450171512340141889/1000000000000000000:ℚ) (3126821767708,3132005802389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12200352448007,12211436946132), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (517672377599762769/500000000000000000:ℚ) (10518209104813,10518967422724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12375650770359,12387701464757), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (508907461482162769/500000000000000000:ℚ) (10260171938990,10260547983891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (203073715920362769/500000000000000000:ℚ) (2691537745591,2696576039000)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T40Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T40Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8245819532795,8253051990569), powerIntervalFromScaled (747879557/803046000:ℚ) (8550681414936,8556769105443)⟩,⟨powerIntervalFromScaled (537526910565038327/1000000000000000000:ℚ) (4048510642374,4053730318298), powerIntervalFromScaled (427838455272262769/500000000000000000:ℚ) (7968949086269,7971527460234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (9207425747/12848736000:ℚ) (4804090748032,4820126369689)⟩,⟨powerIntervalFromScaled (150838564608838327/1000000000000000000:ℚ) (635922064208,638423599317), powerIntervalFromScaled (241006318484562769/500000000000000000:ℚ) (3454110633146,3459346556797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5017730081680,5033483231163)⟩,⟨powerIntervalFromScaled (150838564608838327/1000000000000000000:ℚ) (635922064208,638423599317), powerIntervalFromScaled (251674161558262769/500000000000000000:ℚ) (3679049055832,3684294733289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8550681414936,8556769105443), powerIntervalFromScaled (25337329/26768200:ℚ) (8861590086208,8866459613747)⟩,⟨powerIntervalFromScaled (40779630268778451/125000000000000000:ℚ) (1956150857566,1960703979924), powerIntervalFromScaled (600714180012309063/1000000000000000000:ℚ) (4759956572106,4764994199403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9207425747/12848736000:ℚ) (4804090748032,4820126369689), powerIntervalFromScaled (281975899/377904000:ℚ) (5250819658229,5266217567411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (240689975378709063/1000000000000000000:ℚ) (1256084146425,1259802741465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5017730081680,5033483231163), powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (285949785082009063/1000000000000000000:ℚ) (1614433887954,1618634388353)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8861590086208,8866459613747), powerIntervalFromScaled (49037531/50190375:ℚ) (9501626206621,9503834387559)⟩,⟨powerIntervalFromScaled (3896799801503791/1000000000000000000:ℚ) (3094388255,3130223952), powerIntervalFromScaled (105819407398684229/250000000000000000:ℚ) (2858476283975,2863581520770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5250819658229,5266217567411), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357180242996396209/1000000000000000000:ℚ) (2232165732986,2236940545201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444), powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (311838055103796209/1000000000000000000:ℚ) (1831666980285,1836102372780)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9501626206621,9503834387559), powerIntervalFromScaled (265613603/267682000:ℚ) (9830792238756,9831554850403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25650090377058887/250000000000000000:ℚ) (362759424498,364477827854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6722176197035,6734322921398)⟩,⟨powerIntervalFromScaled (51780707848066113/250000000000000000:ℚ) (1009260566707,1012564059185), powerIntervalFromScaled (47048279427290071/125000000000000000:ℚ) (2409124151638,2414015058590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195)⟩,⟨powerIntervalFromScaled (18551838778141113/250000000000000000:ℚ) (226292054646,227516946032), powerIntervalFromScaled (34386581945240071/125000000000000000:ℚ) (1525925503601,1530018637397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9830792238756,9831554850403), powerIntervalFromScaled (404540561/401523000:ℚ) (10165321114685,10166082239981)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91196450659315623/1000000000000000000:ℚ) (305549808886,307072294576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6722176197035,6734322921398), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (269322654713078621/1000000000000000000:ℚ) (1479529128503,1483563080110), powerIntervalFromScaled (402058054831415623/1000000000000000000:ℚ) (2652153806665,2657174187954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695)⟩,⟨powerIntervalFromScaled (101785120175078621/1000000000000000000:ℚ) (358568470828,360272986763), powerIntervalFromScaled (268720020989215623/1000000000000000000:ℚ) (1474709332911,1478737018569)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10165321114685,10166082239981), powerIntervalFromScaled (543467519/535364000:ℚ) (10334476911111,10336029581658)⟩,⟨powerIntervalFromScaled (19963540085973787/500000000000000000:ℚ) (91743844722,92359181481), powerIntervalFromScaled (82792252383873797/1000000000000000000:ℚ) (265412312968,266788332896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7532652718282,7542360265613)⟩,⟨powerIntervalFromScaled (159647005888223787/500000000000000000:ℚ) (1895805882812,1900303391429), powerIntervalFromScaled (373634308898173797/1000000000000000000:ℚ) (2383509861676,2388385144778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118)⟩,⟨powerIntervalFromScaled (66707516262973787/500000000000000000:ℚ) (531808026860,534036043072), powerIntervalFromScaled (205494499885273797/1000000000000000000:ℚ) (997723819052,1001005947782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10334476911111,10336029581658), powerIntervalFromScaled (164264287/160609200:ℚ) (10505150717468,10507514910443)⟩,⟨powerIntervalFromScaled (6011755271111419/125000000000000000:ℚ) (120311315680,121071482856), powerIntervalFromScaled (10327167638570371/125000000000000000:ℚ) (264595944663,265968899644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7532652718282,7542360265613), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7814023660510,7822789695131)⟩,⟨powerIntervalFromScaled (39570820462511419/125000000000000000:ℚ) (1872263141917,1876738215442), powerIntervalFromScaled (45349970048932871/125000000000000000:ℚ) (2283503548917,2288314034013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488)⟩,⟨powerIntervalFromScaled (13956794595548919/125000000000000000:ℚ) (410313406942,412184721207), powerIntervalFromScaled (22026885035232871/125000000000000000:ℚ) (797573107887,800452153892)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10505150717468,10507514910443), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (38587464126712769/500000000000000000:ℚ) (239593214877,240870499745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7814023660510,7822789695131), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (173143816974612769/500000000000000000:ℚ) (2133704315248,2138405964624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (70278466715362769/500000000000000000:ℚ) (573777775644,576119264760)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (845802061/803046000:ℚ) (11203069024400,11208881940758)⟩,⟨powerIntervalFromScaled (34009029621/5000000000000:ℚ) (6965542355,7038067608), powerIntervalFromScaled (27226567423032093/500000000000000000:ℚ) (144166510912,145040014869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (4081821433/4282912000:ℚ) (8996066794879,9000394028832)⟩,⟨powerIntervalFromScaled (71140811599/312500000000:ℚ) (1158201771143,1161764884882), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24526923723/400000000000:ℚ) (171383126514,172379054106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11203069024400,11208881940758), powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30771529611126213/500000000000000000:ℚ) (172302990871,173302942039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (8996066794879,9000394028832), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (22127294859704629/125000000000000000:ℚ) (802874520179,805765096606), powerIntervalFromScaled (141121641087176213/500000000000000000:ℚ) (1584042452361,1588206886058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (3111040844173787/500000000000000000:ℚ) (6117872412,6182714786), powerIntervalFromScaled (19793746436232871/125000000000000000:ℚ) (682569301230,685185217538)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11742551363997,11751167552009)⟩,⟨powerIntervalFromScaled (5987570264184377/1000000000000000000:ℚ) (5784909502,5846689051), powerIntervalFromScaled (14965193867030489/250000000000000000:ℚ) (165485461271,166455422371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (100510561/100774400:ℚ) (9942491927035,9942752577709)⟩,⟨powerIntervalFromScaled (186829067694184377/1000000000000000000:ℚ) (868501710139,871530984021), powerIntervalFromScaled (63463050490830489/250000000000000000:ℚ) (1357375741165,1361243770603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960)⟩,⟨powerIntervalFromScaled (20037238171494511/250000000000000000:ℚ) (253159708958,254489344191), powerIntervalFromScaled (172837802530915623/1000000000000000000:ℚ) (775404951289,778235233127)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11742551363997,11751167552009), powerIntervalFromScaled (693778087/642436800:ℚ) (11833806635640,11842908402929)⟩,⟨powerIntervalFromScaled (3066811499046097/100000000000000000:ℚ) (62470735418,62924181526), powerIntervalFromScaled (6221792013238127/100000000000000000:ℚ) (175062033198,176074010678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9942491927035,9942752577709), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104778017783,10105258965451)⟩,⟨powerIntervalFromScaled (20443305873826097/100000000000000000:ℚ) (990225918391,993494060542), powerIntervalFromScaled (24222386382858127/100000000000000000:ℚ) (1267761160076,1271497559383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478)⟩,⟨powerIntervalFromScaled (11560548186851873/100000000000000000:ℚ) (431633055792,433570307089), powerIntervalFromScaled (16761107386443903/100000000000000000:ℚ) (741486130748,744240038880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11833806635640,11842908402929), powerIntervalFromScaled (290094229/267682000:ℚ) (11925445896790,11935038537448)⟩,⟨powerIntervalFromScaled (41813753269937423/1000000000000000000:ℚ) (98126095561,98774772863), powerIntervalFromScaled (75928220891421379/1000000000000000000:ℚ) (233976273203,235231565200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104778017783,10105258965451), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10268227586766,10269468726385)⟩,⟨powerIntervalFromScaled (208370734376237423/1000000000000000000:ℚ) (1018130065095,1021449853993), powerIntervalFromScaled (248831082677121379/1000000000000000000:ℚ) (1318444928878,1322256846100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635)⟩,⟨powerIntervalFromScaled (121226845450478621/1000000000000000000:ℚ) (462541569298,464571759258), powerIntervalFromScaled (176207358048762577/1000000000000000000:ℚ) (797522196778,800401131809)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11925445896790,11935038537448), powerIntervalFromScaled (3493371061/3212184000:ℚ) (12017469404520,12027558229904)⟩,⟨powerIntervalFromScaled (6908551916859929/125000000000000000:ℚ) (147321320454,148209367777), powerIntervalFromScaled (91981937902759891/1000000000000000000:ℚ) (309390785365,310926875088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10268227586766,10269468726385), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10433103268615,10435123325558)⟩,⟨powerIntervalFromScaled (26813988221184929/125000000000000000:ℚ) (1062130960611,1065529982275), powerIntervalFromScaled (257703768905159891/1000000000000000000:ℚ) (1387478124575,1391388446763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406)⟩,⟨powerIntervalFromScaled (124788754167940109/1000000000000000000:ℚ) (482469844931,484558378723), powerIntervalFromScaled (22847914276915071/125000000000000000:ℚ) (841242630311,844215186245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (12017469404520,12027558229904), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12109877415170,12120467753865)⟩,⟨powerIntervalFromScaled (71073333780203551/1000000000000000000:ℚ) (212506315250,213675722510), powerIntervalFromScaled (22083115430761381/200000000000000000:ℚ) (403699212803,405549752730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10433103268615,10435123325558), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10599407035588,10602224866370)⟩,⟨powerIntervalFromScaled (222897622529703551/1000000000000000000:ℚ) (1123147217849,1126651827350), powerIntervalFromScaled (53770438148861381/200000000000000000:ℚ) (1475765989387,1479795050667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667)⟩,⟨powerIntervalFromScaled (25251050776218619/200000000000000000:ℚ) (490750877578,492863306855), powerIntervalFromScaled (187298294599996449/1000000000000000000:ℚ) (871680812783,874716621131)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12109877415170,12120467753865), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12202670184356,12213767382132)⟩,⟨powerIntervalFromScaled (22316767671137313/250000000000000000:ℚ) (296179423428,297668429467), powerIntervalFromScaled (131263431129981279/1000000000000000000:ℚ) (519361397152,521554867895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10599407035588,10602224866370), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10767140848402,10770775440058)⟩,⟨powerIntervalFromScaled (58391566222987313/250000000000000000:ℚ) (1202300169333,1205934735507), powerIntervalFromScaled (282310469088181279/1000000000000000000:ℚ) (1584591737773,1588756830662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965)⟩,⟨powerIntervalFromScaled (125592599655618721/1000000000000000000:ℚ) (487003530283,489105171273), powerIntervalFromScaled (47428579374687687/250000000000000000:ℚ) (888107328502,891176638183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12202670184356,12213767382132), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (2197717559310753/20000000000000000:ℚ) (400881303036,402722945361), powerIntervalFromScaled (38639464508083887/250000000000000000:ℚ) (658890201998,661448645482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10767140848402,10770775440058), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (4931078081088753/20000000000000000:ℚ) (1300906480804,1304692586189), powerIntervalFromScaled (74527697906933887/250000000000000000:ℚ) (1715408327927,1719722880680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (30692244154116113/250000000000000000:ℚ) (471137174845,473192677544), powerIntervalFromScaled (3799914139721247/20000000000000000:ℚ) (890026734227,893099930011)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (592428771/535364000:ℚ) (12483359588479,12496009609410)⟩,⟨powerIntervalFromScaled (123516830239703791/1000000000000000000:ℚ) (475323421622,477391170766), powerIntervalFromScaled (217963826049905197/1000000000000000000:ℚ) (1087118416905,1090561268142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11278941999007,11285142091644)⟩,⟨powerIntervalFromScaled (244603582016303791/1000000000000000000:ℚ) (1285944092856,1289707911119), powerIntervalFromScaled (353917957109305197/1000000000000000000:ℚ) (2202531101960,2207284558091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167)⟩,⟨powerIntervalFromScaled (80119955747494803/1000000000000000000:ℚ) (253026307807,254355433428), powerIntervalFromScaled (219038741635996209/1000000000000000000:ℚ) (1094936524418,1098392919831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12483359588479,12496009609410), powerIntervalFromScaled (894763313/803046000:ℚ) (12672414304569,12686126583140)⟩,⟨powerIntervalFromScaled (44275224206489683/250000000000000000:ℚ) (803419870822,806311630529), powerIntervalFromScaled (141112966171220487/500000000000000000:ℚ) (1583900618820,1588064882259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11278941999007,11285142091644), powerIntervalFromScaled (550579343/513949440:ℚ) (11627328435674,11635336163319)⟩,⟨powerIntervalFromScaled (70544984702014683/250000000000000000:ℚ) (1583524644480,1587688456511), powerIntervalFromScaled (201333845644820487/500000000000000000:ℚ) (2658013538181,2663036637019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709)⟩,⟨powerIntervalFromScaled (29116154971829513/500000000000000000:ℚ) (158968827601,159909746635), powerIntervalFromScaled (52324303832735317/250000000000000000:ℚ) (1024730763596,1028062608681)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12672414304569,12686126583140), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12863014128857,12877810457353)⟩,⟨powerIntervalFromScaled (120445887885252573/500000000000000000:ℚ) (1257618453959,1261339397210), powerIntervalFromScaled (356831624714717303/1000000000000000000:ℚ) (2228992960509,2233765513227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11627328435674,11635336163319), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11981481165372,11991375557968)⟩,⟨powerIntervalFromScaled (164767632854502573/500000000000000000:ℚ) (1985024075477,1989602863086), powerIntervalFromScaled (461340211604217303/1000000000000000000:ℚ) (3240457902181,3245665239675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724)⟩,⟨powerIntervalFromScaled (27152020428282697/1000000000000000000:ℚ) (52317058363,52710124120), powerIntervalFromScaled (95260943683297427/500000000000000000:ℚ) (893619383806,896699837533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12863014128857,12877810457353), powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731)⟩,⟨powerIntervalFromScaled (315110283547730427/1000000000000000000:ℚ) (1859730674272,1864193633088), powerIntervalFromScaled (110493194488284229/250000000000000000:ℚ) (3044217425914,3049380838504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11981481165372,11991375557968), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12341415218196,12353276314673)⟩,⟨powerIntervalFromScaled (386888989053530427/1000000000000000000:ℚ) (2507665722900,2512613152351), powerIntervalFromScaled (132531518575409229/250000000000000000:ℚ) (3967572790942,3972802432264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496335019069573/1000000000000000000:ℚ) (708758317527,711436433536)⟩⟩]))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731), powerIntervalFromScaled (365249513/321218400:ℚ) (13248857100981,13265887446373)⟩,⟨powerIntervalFromScaled (49995019502415951/125000000000000000:ℚ) (2632020140189,2637031043249), powerIntervalFromScaled (537827573569058589/1000000000000000000:ℚ) (4051809602653,4057028823183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12341415218196,12353276314673), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12707145459474,12721054298849)⟩,⟨powerIntervalFromScaled (56805433846465951/125000000000000000:ℚ) (3170136637456,3175330237294), powerIntervalFromScaled (609202158132258589/1000000000000000000:ℚ) (4858240192026,4863240207586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15627644319596549/125000000000000000:ℚ) (483779215883,485871541385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13248857100981,13265887446373), powerIntervalFromScaled (919243939/803046000:ℚ) (13444104220960,13462284801928)⟩,⟨powerIntervalFromScaled (247815381337429471/500000000000000000:ℚ) (3597171219456,3602415680200), powerIntervalFromScaled (644562508539509063/1000000000000000000:ℚ) (5274380440394,5279190479433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12707145459474,12721054298849), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13078686593754,13094725206421)⟩,⟨powerIntervalFromScaled (266193361112779471/500000000000000000:ℚ) (3992241563039,3997468414082), powerIntervalFromScaled (698733672690209063/1000000000000000000:ℚ) (5932272777339,5936688356119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123055593190309063/1000000000000000000:ℚ) (472740191121,474800389537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13444104220960,13462284801928), powerIntervalFromScaled (616909397/535364000:ℚ) (13640904393682,13660257539740)⟩,⟨powerIntervalFromScaled (602299203311538327/1000000000000000000:ℚ) (4778261951994,4783292791361), powerIntervalFromScaled (762333980262941889/1000000000000000000:ℚ) (6734887367372,6738681814704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13078686593754,13094725206421), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13456053168636,13474304567845)⟩,⟨powerIntervalFromScaled (620894500501038327/1000000000000000000:ℚ) (4994653894270,4999597024839), powerIntervalFromScaled (798875742983541889/1000000000000000000:ℚ) (7210231427616,7213592643509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (192656778947441889/1000000000000000000:ℚ) (908242418459,911352202005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13640904393682,13660257539740), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (445644780316012769/500000000000000000:ℚ) (8456611182815,8458631425923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13456053168636,13474304567845), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (454887341568312769/500000000000000000:ℚ) (8713290214579,8715000457136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (136135430843112769/500000000000000000:ℚ) (1503179452367,1507243827160)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T40Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T40Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T40Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T40Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T40Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T40Pack4Fast.wy smallRowParametersB9T40Pack4Fast.wz smallRowParametersB9T40Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9348070273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4688102273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-84091/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9766245273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3019781273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-198019/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T39Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T40Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
