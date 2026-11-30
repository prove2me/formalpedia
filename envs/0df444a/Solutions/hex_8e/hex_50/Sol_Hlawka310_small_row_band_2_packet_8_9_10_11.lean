-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_8_9_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:04:31.753066+00:00
-- url     : https://prove2.me/submissions/dd45c810-6149-49a4-a340-5207dfe6d016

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

def smallRowParametersB2T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7141062273129/8000000000000:ℚ),(3223470273129/8000000000000:ℚ),(107147/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (44982853/535364000:ℚ) (51164340841,52447332557)⟩,⟨powerIntervalFromScaled (2558217041937231/500000000000000000:ℚ) (4249047839,4298977936), powerIntervalFromScaled (310228034622494931/500000000000000000:ℚ) (4953740180671,4958979069387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (51164340841,52447332557), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (122474974168701279/250000000000000000:ℚ) (3498900307770,3504433633707), powerIntervalFromScaled (218826271557142783/250000000000000000:ℚ) (8220082470477,8222507253289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (117354553479626279/250000000000000000:ℚ) (3285756521096,3291264033117), powerIntervalFromScaled (217514707257917783/250000000000000000:ℚ) (8147677224450,8150189152579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (110601489136501279/250000000000000000:ℚ) (3011309425037,3016752830555), powerIntervalFromScaled (217367505739867783/250000000000000000:ℚ) (8139563749878,8142085383105)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (257351689/1070728000:ℚ) (479960998674,486852573120)⟩,⟨powerIntervalFromScaled (204895784938626071/250000000000000000:ℚ) (7461652236878,7464940599907), powerIntervalFromScaled (909278996481318553/1000000000000000000:ℚ) (8693900939291,8695732159482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332)⟩,⟨powerIntervalFromScaled (198884805083326071/250000000000000000:ℚ) (7141737072499,7145355594874), powerIntervalFromScaled (889024301560918553/1000000000000000000:ℚ) (8410392991544,8412584171793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530)⟩,⟨powerIntervalFromScaled (189266112978376071/250000000000000000:ℚ) (6639265707318,6643358901804), powerIntervalFromScaled (862245703502718553/1000000000000000000:ℚ) (8040227206670,8042866674186)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (479960998674,486852573120), powerIntervalFromScaled (584166857/2141456000:ℚ) (628511349425,636729317366)⟩,⟨powerIntervalFromScaled (86855467551899091/100000000000000000:ℚ) (8126955832494,8129492522815), powerIntervalFromScaled (914147547816563913/1000000000000000000:ℚ) (8762494537182,8764236561540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332), powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005)⟩,⟨powerIntervalFromScaled (84332272005509091/100000000000000000:ℚ) (7781892307393,7784829520711), powerIntervalFromScaled (890308105690363913/1000000000000000000:ℚ) (8428273011846,8430441909816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530), powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163)⟩,⟨powerIntervalFromScaled (79836660703929091/100000000000000000:ℚ) (7179123146477,7182704179118), powerIntervalFromScaled (852085864259563913/1000000000000000000:ℚ) (7901189773703,7903991066232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (628511349425,636729317366), powerIntervalFromScaled (5106487/16730125:ℚ) (798448823711,807980454310)⟩,⟨powerIntervalFromScaled (175969529284231407/200000000000000000:ℚ) (8282941389219,8285289738856), powerIntervalFromScaled (185048357305439081/200000000000000000:ℚ) (8919446362204,8920981268444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (170768173393831407/200000000000000000:ℚ) (7925151411291,7927925075460), powerIntervalFromScaled (180039439917339081/200000000000000000:ℚ) (8566409217110,8568404055834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163), powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535)⟩,⟨powerIntervalFromScaled (160379648219731407/200000000000000000:ℚ) (7225909153158,7229442857950), powerIntervalFromScaled (171099134761559081/200000000000000000:ℚ) (7947766332076,7950513820794)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (798448823711,807980454310), powerIntervalFromScaled (144618763/428291200:ℚ) (990088683215,1000896663693)⟩,⟨powerIntervalFromScaled (886627309308783611/1000000000000000000:ℚ) (8377041778528,8379274368671), powerIntervalFromScaled (931864158790507863/1000000000000000000:ℚ) (9013558701318,9014967419018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475)⟩,⟨powerIntervalFromScaled (860269969730583611/1000000000000000000:ℚ) (8013128436641,8015799729782), powerIntervalFromScaled (906025160068307863/1000000000000000000:ℚ) (8648153682866,8650043938902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986)⟩,⟨powerIntervalFromScaled (800832036679483611/1000000000000000000:ℚ) (7211774140359,7215322192007), powerIntervalFromScaled (854333763712807863/1000000000000000000:ℚ) (7931885276695,7934651156936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (990088683215,1000896663693), powerIntervalFromScaled (396278647/1070728000:ℚ) (1203718180381,1215742516180)⟩,⟨powerIntervalFromScaled (888889661582233143/1000000000000000000:ℚ) (8408518515428,8410712028363), powerIntervalFromScaled (2918779406065153/3125000000000000:ℚ) (9044113273023,9045480703993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (862615738677933143/1000000000000000000:ℚ) (8045305794610,8047939282389), powerIntervalFromScaled (1418435453765389/1562500000000000:ℚ) (8673079010881,8674937146291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098)⟩,⟨powerIntervalFromScaled (795170233490433143/1000000000000000000:ℚ) (7136862636628,7140486025307), powerIntervalFromScaled (2651883918897653/3125000000000000:ℚ) (7853704010572,7856559732341)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1203718180381,1215742516180), powerIntervalFromScaled (862020773/2141456000:ℚ) (1439601422525,1452761029619)⟩,⟨powerIntervalFromScaled (886634571337291117/1000000000000000000:ℚ) (8377142756606,8379375221672), powerIntervalFromScaled (931677258803197991/1000000000000000000:ℚ) (9010898275564,9012310580794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (860886693724291117/1000000000000000000:ℚ) (8021584151585,8024245528838), powerIntervalFromScaled (905528032913197991/1000000000000000000:ℚ) (8641171147402,8643070382307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271)⟩,⟨powerIntervalFromScaled (784918026772091117/1000000000000000000:ℚ) (7001855208728,7005611378479), powerIntervalFromScaled (838309373766997991/1000000000000000000:ℚ) (7713904994540,7716918441753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1439601422525,1452761029619), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (87986574071755097/100000000000000000:ℚ) (8283192080743,8285540124114), powerIntervalFromScaled (924872339256434071/1000000000000000000:ℚ) (8914205376787,8915747266572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (85509432930065097/100000000000000000:ℚ) (7942279580845,7945033429054), powerIntervalFromScaled (899227206746634071/1000000000000000000:ℚ) (8552828021127,8554840122175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271), powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787)⟩,⟨powerIntervalFromScaled (77008372250075097/100000000000000000:ℚ) (6807977406261,6811917391731), powerIntervalFromScaled (823463688045234071/1000000000000000000:ℚ) (7513704319948,7516936989995)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (107041121/214145600:ℚ) (2283139146307,2299026437919)⟩,⟨powerIntervalFromScaled (209527054344202167/250000000000000000:ℚ) (7711181051950,7714197534796), powerIntervalFromScaled (925999645076291743/1000000000000000000:ℚ) (8930200446209,8931721008283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (204167185078227167/250000000000000000:ℚ) (7422636017347,7425965767988), powerIntervalFromScaled (901309668051991743/1000000000000000000:ℚ) (8581993762436,8583968752619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3542749218153,3560050705061)⟩,⟨powerIntervalFromScaled (178001447665652167/250000000000000000:ℚ) (6065970349332,6070534966748), powerIntervalFromScaled (816475747666491743/1000000000000000000:ℚ) (7420054663626,7423387141660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2283139146307,2299026437919), powerIntervalFromScaled (151167271/267682000:ℚ) (2960848781643,2977815878413)⟩,⟨powerIntervalFromScaled (159495600629106319/200000000000000000:ℚ) (7167366541069,7170959394532), powerIntervalFromScaled (885929622499474469/1000000000000000000:ℚ) (8367342304077,8369586899965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (156249988645226319/200000000000000000:ℚ) (6953752730872,6957555268193), powerIntervalFromScaled (864533305208774469/1000000000000000000:ℚ) (8071640101810,8074242505296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3542749218153,3560050705061), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024)⟩,⟨powerIntervalFromScaled (130964856256886319/200000000000000000:ℚ) (5362794782970,5367825365011), powerIntervalFromScaled (759968615314874469/1000000000000000000:ℚ) (6676781960358,6680841637476)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2960848781643,2977815878413), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (415802560917962769/500000000000000000:ℚ) (7623286271619,7626399927556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (344477476631612769/500000000000000000:ℚ) (5779173663854,5783943992361)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231784913450923929/250000000000000000:ℚ) (8946385097649,8947884035407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231784913450923929/250000000000000000:ℚ) (8946385097649,8947884035407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187610956519073929/250000000000000000:ℚ) (6553993615752,6558161804765)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (89889427/66920500:ℚ) (18692905133084,18748144677829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (122373705188942783/250000000000000000:ℚ) (3494643395832,3500176401528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70779614989467783/250000000000000000:ℚ) (1561214640254,1565583575132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672)⟩,⟨powerIntervalFromScaled (280569999644750969/1000000000000000000:ℚ) (1540576688542,1544918805284), powerIntervalFromScaled (211594294135017783/250000000000000000:ℚ) (7823408229020,7826298451165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18692905133084,18748144677829), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (32199828120926279/250000000000000000:ℚ) (489848117419,492076448930), powerIntervalFromScaled (739609581808742599/1000000000000000000:ℚ) (6415215783242,6419502447435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (465561194105542599/1000000000000000000:ℚ) (3246101115595,3251601568192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672), powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313)⟩,⟨powerIntervalFromScaled (120702637938676279/250000000000000000:ℚ) (3424639361574,3430165974580), powerIntervalFromScaled (1134070824990742599/1000000000000000000:ℚ) (12030753918731,12034106394724)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (1646621269/1070728000:ℚ) (24903412899867,25010824849858)⟩,⟨powerIntervalFromScaled (104763295217156493/250000000000000000:ℚ) (2780316316115,2785676691654), powerIntervalFromScaled (381175834992344931/500000000000000000:ℚ) (6707617046475,6711648937877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705)⟩,⟨powerIntervalFromScaled (36816460533056493/250000000000000000:ℚ) (596619330125,599155562695), powerIntervalFromScaled (225522925234694931/500000000000000000:ℚ) (3098255608019,3103723241552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863)⟩,⟨powerIntervalFromScaled (202498666910581493/250000000000000000:ℚ) (7333534970877,7336958079601), powerIntervalFromScaled (587880340592594931/500000000000000000:ℚ) (12686228112918,12690777814127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (24903412899867,25010824849858), powerIntervalFromScaled (429021187/267682000:ℚ) (27183307122314,27311835475017)⟩,⟨powerIntervalFromScaled (512988103954944223/1000000000000000000:ℚ) (3744255286519,3749794192509), powerIntervalFromScaled (878868225076459363/1000000000000000000:ℚ) (8269375403612,8271740309637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (204380324781944223/1000000000000000000:ℚ) (966439122600,969843291659), powerIntervalFromScaled (528003257418959363/1000000000000000000:ℚ) (3906652753415,3912181941168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245)⟩,⟨powerIntervalFromScaled (922538297415144223/1000000000000000000:ℚ) (8881117451831,8882703323835), powerIntervalFromScaled (1311325515199259363/1000000000000000000:ℚ) (14892707594518,14901649281827)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27183307122314,27311835475017), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29568952594916,29720551586081)⟩,⟨powerIntervalFromScaled (303576616568863277/500000000000000000:ℚ) (4798224176491,4803529147604), powerIntervalFromScaled (497917891248542781/500000000000000000:ℚ) (9938775523141,9938867368807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (129734641243063277/500000000000000000:ℚ) (1373129189709,1377237795404), powerIntervalFromScaled (301547593356142781/500000000000000000:ℚ) (4751101275661,4756424784779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806)⟩,⟨powerIntervalFromScaled (517701617151213277/500000000000000000:ℚ) (10524541557800,10525352464209), powerIntervalFromScaled (723719215934792781/500000000000000000:ℚ) (17218654329425,17232760953161)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29568952594916,29720551586081), powerIntervalFromScaled (3640559933/2141456000:ℚ) (30801590498835,30965474049581)⟩,⟨powerIntervalFromScaled (6054054312787259/7812500000000000:ℚ) (6870979928302,6874861080125), powerIntervalFromScaled (986004449361243939/1000000000000000000:ℚ) (9794709310916,9795015035122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366)⟩,⟨powerIntervalFromScaled (12059054376677161/31250000000000000:ℚ) (2462627463731,2467825879972), powerIntervalFromScaled (571452907439743939/1000000000000000000:ℚ) (4388828211035,4394270218603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022)⟩,⟨powerIntervalFromScaled (38186147418220911/31250000000000000:ℚ) (13425395906025,13431356939361), powerIntervalFromScaled (1447215178405343939/1000000000000000000:ℚ) (17214751798767,17228849339948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (30801590498835,30965474049581), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (412389524941637231/500000000000000000:ℚ) (7531374344592,7534587985225), powerIntervalFromScaled (521055697580475983/500000000000000000:ℚ) (10624892420554,10625863021440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (207111135900887231/500000000000000000:ℚ) (2733274093246,2738614093620), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (640621380021787231/500000000000000000:ℚ) (14393373971198,14401275681518), powerIntervalFromScaled (756476647930725983/500000000000000000:ℚ) (18375985917326,18392843734283)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (221487453/428291200:ℚ) (2454648171500,2470888528121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206972787016294931/500000000000000000:ℚ) (2730587476638,2735926276777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2454648171500,2470888528121), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3416134065558,3433403797263)⟩,⟨powerIntervalFromScaled (42887104862251279/250000000000000000:ℚ) (746875789904,749797291195), powerIntervalFromScaled (467830507709442599/1000000000000000000:ℚ) (3269414057261,3274918747764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242)⟩,⟨powerIntervalFromScaled (73754097687776279/250000000000000000:ℚ) (1658721877060,1663212048029), powerIntervalFromScaled (569262816408242599/1000000000000000000:ℚ) (4364096393298,4369544890644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292)⟩,⟨powerIntervalFromScaled (63026346511526279/250000000000000000:ℚ) (1316162586242,1320184910742), powerIntervalFromScaled (546571526896542599/1000000000000000000:ℚ) (4110508877618,4116011533726)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3416134065558,3433403797263), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3960371222365,3977630709460)⟩,⟨powerIntervalFromScaled (313579999661450969/1000000000000000000:ℚ) (1814582945429,1819249164291), powerIntervalFromScaled (454983050362997619/1000000000000000000:ℚ) (3138139227361,3143616739620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018)⟩,⟨powerIntervalFromScaled (448073407405650969/1000000000000000000:ℚ) (3068253449111,3073713142677), powerIntervalFromScaled (578289404746597619/1000000000000000000:ℚ) (4466317488192,4471737809960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292), powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572)⟩,⟨powerIntervalFromScaled (392826369050250969/1000000000000000000:ℚ) (2528051034223,2533287603278), powerIntervalFromScaled (535464391625697619/1000000000000000000:ℚ) (3988166942048,3993687395745)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3960371222365,3977630709460), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (2642613326225727/7812500000000000:ℚ) (2028563842049,2033439199993), powerIntervalFromScaled (118505807684092783/250000000000000000:ℚ) (3333303982313,3338819009847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (15120982960656033/31250000000000000:ℚ) (3435719812142,3441247579334), powerIntervalFromScaled (152110702974342783/250000000000000000:ℚ) (4813230221537,4818529142859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (12960841063474783/31250000000000000:ℚ) (2738370468529,2743712734769), powerIntervalFromScaled (138314482649117783/250000000000000000:ℚ) (4184726744500,4190215923339)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4857187478985,4873682556352)⟩,⟨powerIntervalFromScaled (95225035357826071/250000000000000000:ℚ) (2415908805381,2421078379177), powerIntervalFromScaled (28025221571215099/62500000000000000:ℚ) (3071581051382,3077041647280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102)⟩,⟨powerIntervalFromScaled (133028437739076071/250000000000000000:ℚ) (3951493877537,3957018573966), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484)⟩,⟨powerIntervalFromScaled (113866687154526071/250000000000000000:ℚ) (3143050331030,3148529006762), powerIntervalFromScaled (32808803847777599/62500000000000000:ℚ) (3873352067698,3878884090256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4857187478985,4873682556352), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5177762754369,5193787810537)⟩,⟨powerIntervalFromScaled (23878935046535897/62500000000000000:ℚ) (2426770880100,2431947280170), powerIntervalFromScaled (448118044518218553/1000000000000000000:ℚ) (3068703298455,3074163114323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (33680973404754647/62500000000000000:ℚ) (4025833890744,4031349458569), powerIntervalFromScaled (599406343263018553/1000000000000000000:ℚ) (4708395191544,4713734894018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405)⟩,⟨powerIntervalFromScaled (28395883178610897/62500000000000000:ℚ) (3131554460515,3137030394646), powerIntervalFromScaled (522754393307018553/1000000000000000000:ℚ) (3849632249788,3855166029072)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5177762754369,5193787810537), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5509227922658,5524669167835)⟩,⟨powerIntervalFromScaled (37976069047209091/100000000000000000:ℚ) (2405280180140,2410443003196), powerIntervalFromScaled (444367372247063913/1000000000000000000:ℚ) (3030978155273,3036427368453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (54223401733939091/100000000000000000:ℚ) (4062591503731,4068101792399), powerIntervalFromScaled (601328432147863913/1000000000000000000:ℚ) (4730631972345,4735963315417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115)⟩,⟨powerIntervalFromScaled (44936412284409091/100000000000000000:ℚ) (3081269705732,3086732897983), powerIntervalFromScaled (516730468531163913/1000000000000000000:ℚ) (3784524080370,3790061547322)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5509227922658,5524669167835), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5679057171258,5694162717021)⟩,⟨powerIntervalFromScaled (78245884030011407/200000000000000000:ℚ) (2512940561193,2518168547159), powerIntervalFromScaled (424488703194071391/1000000000000000000:ℚ) (2833552710518,2838934699825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523)⟩,⟨powerIntervalFromScaled (111306211279971407/200000000000000000:ℚ) (4221212707170,4226694532226), powerIntervalFromScaled (587146270480771391/1000000000000000000:ℚ) (4567350867879,4572739882527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851)⟩,⟨powerIntervalFromScaled (91871713693411407/200000000000000000:ℚ) (3182654339473,3188141977074), powerIntervalFromScaled (494203350664371391/1000000000000000000:ℚ) (3544227369357,3549763623730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5679057171258,5694162717021), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5851624309089,5866364370572)⟩,⟨powerIntervalFromScaled (387336880508169759/1000000000000000000:ℚ) (2476230899186,2481437461713), powerIntervalFromScaled (84037440868779081/200000000000000000:ℚ) (2791396393932,2796761393426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (555472032112069759/1000000000000000000:ℚ) (4209396517154,4214880775920), powerIntervalFromScaled (117140345359539081/200000000000000000:ℚ) (4550823058403,4556217426508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171)⟩,⟨powerIntervalFromScaled (453897719648269759/1000000000000000000:ℚ) (3127128568429,3132603430125), powerIntervalFromScaled (97687210338459081/200000000000000000:ℚ) (3483524720478,3489056852902)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5851624309089,5866364370572), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6026934342884,6041278699492)⟩,⟨powerIntervalFromScaled (382589105728883611/1000000000000000000:ℚ) (2431690811009,2436870278904), powerIntervalFromScaled (83005719873561793/200000000000000000:ℚ) (2741108015407,2746451492874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786)⟩,⟨powerIntervalFromScaled (553562909299483611/1000000000000000000:ℚ) (4188122091430,4193610606065), powerIntervalFromScaled (116681154844781793/200000000000000000:ℚ) (4524593371292,4529996049861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921)⟩,⟨powerIntervalFromScaled (447487306985983611/1000000000000000000:ℚ) (3062348736094,3067806815130), powerIntervalFromScaled (96343361803281793/200000000000000000:ℚ) (3413227938283,3418753306231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6026934342884,6041278699492), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6204992218949,6218910218984)⟩,⟨powerIntervalFromScaled (376988498639931331/1000000000000000000:ℚ) (2379484418244,2384630562477), powerIntervalFromScaled (409015606873207863/1000000000000000000:ℚ) (2682861872996,2688178684990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (550806023379031331/1000000000000000000:ℚ) (4157461606959,4162955968892), powerIntervalFromScaled (580261056321007863/1000000000000000000:ℚ) (4488746086515,4494159752545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617)⟩,⟨powerIntervalFromScaled (440129435576631331/1000000000000000000:ℚ) (2988532403334,2993968841683), powerIntervalFromScaled (474048009207707863/1000000000000000000:ℚ) (3333560415301,3339075480587)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6204992218949,6218910218984), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6569370990203,6582342620073)⟩,⟨powerIntervalFromScaled (352229651192933143/1000000000000000000:ℚ) (2153101734251,2158082908427), powerIntervalFromScaled (644561025574139/1562500000000000:ℚ) (2716750047885,2722082603088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (531749565484533143/1000000000000000000:ℚ) (3947514381615,3953039507721), powerIntervalFromScaled (1833244780148903/3125000000000000:ℚ) (4561537051701,4566927959753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730)⟩,⟨powerIntervalFromScaled (411571017227233143/1000000000000000000:ℚ) (2707566402355,2712894754366), powerIntervalFromScaled (743437743857889/1562500000000000:ℚ) (3351709445299,3357227107222)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6569370990203,6582342620073), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6944799042065,6956696632697)⟩,⟨powerIntervalFromScaled (336241011029491117/1000000000000000000:ℚ) (2010817717027,2015677075240), powerIntervalFromScaled (395111977820997991/1000000000000000000:ℚ) (2549728114091,2554976758954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (521482827949991117/1000000000000000000:ℚ) (3835859214969,3841393913474), powerIntervalFromScaled (574995264653697991/1000000000000000000:ℚ) (4428925314796,4434356355655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6391652734619,6405098095961)⟩,⟨powerIntervalFromScaled (391400864703091117/1000000000000000000:ℚ) (2514561393241,2519790306412), powerIntervalFromScaled (454602713750197991/1000000000000000000:ℚ) (3134279308167,3139755897869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6944799042065,6956696632697), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7331313919918,7342006509252)⟩,⟨powerIntervalFromScaled (31688280065425097/100000000000000000:ℚ) (1842780088764,1847475949657), powerIntervalFromScaled (374352577302434071/1000000000000000000:ℚ) (2355039517093,2360169467419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (50786555627915097/100000000000000000:ℚ) (3689359745642,3694899562258), powerIntervalFromScaled (560021247924834071/1000000000000000000:ℚ) (4260229988358,4265703424573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6391652734619,6405098095961), powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544)⟩,⟨powerIntervalFromScaled (36747700862505097/100000000000000000:ℚ) (2291659370505,2296745544164), powerIntervalFromScaled (429667208047034071/1000000000000000000:ℚ) (2884571879442,2889973168996)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7331313919918,7342006509252), powerIntervalFromScaled (814772927/856582400:ℚ) (8988964265727,8993463564510)⟩,⟨powerIntervalFromScaled (42166126179427167/250000000000000000:ℚ) (728470938690,731347905245), powerIntervalFromScaled (381112145138374469/1000000000000000000:ℚ) (2417888000410,2423058823501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (95698162059727167/250000000000000000:ℚ) (2433594973902,2438775625114), powerIntervalFromScaled (572587053261774469/1000000000000000000:ℚ) (4401653257073,4407091816647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8703296954170,8708973647616)⟩,⟨powerIntervalFromScaled (49278374101777167/250000000000000000:ℚ) (916295175693,919596442377), powerIntervalFromScaled (431862529252474469/1000000000000000000:ℚ) (2906288313678,2911697404872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8988964265727,8993463564510), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (114396786713762769/500000000000000000:ℚ) (1141023740476,1144756771448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8703296954170,8708973647616), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (128680152291612769/500000000000000000:ℚ) (1356735312593,1360819459893)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15022294858872,15051159005509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3774259005509/10000000000000:ℚ) (2383548598629,2388697398476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1135459393803/2500000000000:ℚ) (3130029213196,3135504778809)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15022294858872,15051159005509), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17395884990596,17441374586586)⟩,⟨powerIntervalFromScaled (233566461565283611/1000000000000000000:ℚ) (1176226330662,1180020577365), powerIntervalFromScaled (557589940167534071/1000000000000000000:ℚ) (4233037938131,4238517277795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246226186457634071/1000000000000000000:ℚ) (1271240579674,1275192252477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212), powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884)⟩,⟨powerIntervalFromScaled (309808466565683611/1000000000000000000:ℚ) (1782555019856,1787186768386), powerIntervalFromScaled (682748104797334071/1000000000000000000:ℚ) (5702712736885,5707534337873)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17395884990596,17441374586586), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18651821264645,18706745252387)⟩,⟨powerIntervalFromScaled (41643610631519091/100000000000000000:ℚ) (2754799937780,2760149411542), powerIntervalFromScaled (120677489341679081/200000000000000000:ℚ) (4754490077409,4759812276761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436)⟩,⟨powerIntervalFromScaled (10720437216159091/100000000000000000:ℚ) (373908693450,375762296060), powerIntervalFromScaled (55938596202659081/200000000000000000:ℚ) (1533494798579,1537827616990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091)⟩,⟨powerIntervalFromScaled (54066133264089091/100000000000000000:ℚ) (4045262266108,4050775106236), powerIntervalFromScaled (151058474955759081/200000000000000000:ℚ) (6616407159854,6620520620237)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18651821264645,18706745252387), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19297155440207,19357085200883)⟩,⟨powerIntervalFromScaled (31952741766423397/62500000000000000:ℚ) (3725534096949,3731073450473), powerIntervalFromScaled (614165312505018553/1000000000000000000:ℚ) (4880000340265,4885271492627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648)⟩,⟨powerIntervalFromScaled (11867265215029647/62500000000000000:ℚ) (867214616183,870411155140), powerIntervalFromScaled (284285020181518553/1000000000000000000:ℚ) (1570691006966,1575072117942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20943128145483,21016282471755)⟩,⟨powerIntervalFromScaled (41372733534954647/62500000000000000:ℚ) (5449065500004,5454046032402), powerIntervalFromScaled (780085039592218553/1000000000000000000:ℚ) (6938498680263,6942315817165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19297155440207,19357085200883), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (135650985271801071/250000000000000000:ℚ) (4066671100190,4072180772011), powerIntervalFromScaled (40605768407302599/62500000000000000:ℚ) (5301054863282,5306119984106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (53787443870576071/250000000000000000:ℚ) (1042307919122,1045860384193), powerIntervalFromScaled (19600799556990099/62500000000000000:ℚ) (1814862227064,1819528742739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20943128145483,21016282471755), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (176800302903701071/250000000000000000:ℚ) (6005825522390,6010435002579), powerIntervalFromScaled (51878511106271349/62500000000000000:ℚ) (7602398665240,7605535190358)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20622667512569,20693197303050)⟩,⟨powerIntervalFromScaled (572718684810101103/1000000000000000000:ℚ) (4403142537810,4408580693347), powerIntervalFromScaled (171000020819467783/250000000000000000:ℚ) (5718109318688,5722920718472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808)⟩,⟨powerIntervalFromScaled (239165824409901103/1000000000000000000:ℚ) (1217959000222,1221823764342), powerIntervalFromScaled (85427045113417783/250000000000000000:ℚ) (2059119239997,2064021599644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345)⟩,⟨powerIntervalFromScaled (751614994826501103/1000000000000000000:ℚ) (6569052257910,6573207323905), powerIntervalFromScaled (219809689601842783/250000000000000000:ℚ) (8274506830400,8276865477789)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20622667512569,20693197303050), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20961320610157,21034624633517)⟩,⟨powerIntervalFromScaled (620878253866442909/1000000000000000000:ℚ) (4958701680862,4963938339199), powerIntervalFromScaled (170657880529028889/250000000000000000:ℚ) (5701279703615,5706102250900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598)⟩,⟨powerIntervalFromScaled (281214719841942909/1000000000000000000:ℚ) (1545789443485,1550138373081), powerIntervalFromScaled (84307132431053889/250000000000000000:ℚ) (2019515060958,2024382289955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345), powerIntervalFromScaled (76085769667/51394944000:ℚ) (22972700305511,23063004161407)⟩,⟨powerIntervalFromScaled (814496400068442909/1000000000000000000:ℚ) (7393596717475,7396957072394), powerIntervalFromScaled (221367368726278889/250000000000000000:ℚ) (8360947150282,8363199652674)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20961320610157,21034624633517), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21302889140569,21379017637318)⟩,⟨powerIntervalFromScaled (4964359637113227/7812500000000000:ℚ) (5130777814532,5135932549183), powerIntervalFromScaled (27936033792332697/40000000000000000:ℚ) (5896160046691,5900848990024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (9147335123093533/31250000000000000:ℚ) (1639711634800,1644178863362), powerIntervalFromScaled (13995341351636697/40000000000000000:ℚ) (2132028872208,2136992921626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (22972700305511,23063004161407), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066)⟩,⟨powerIntervalFromScaled (13071500048217079/15625000000000000:ℚ) (7690442822014,7693482368627), powerIntervalFromScaled (36357848131324697/40000000000000000:ℚ) (8689218488628,8691055768071)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21302889140569,21379017637318), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21647375772477,21726379255447)⟩,⟨powerIntervalFromScaled (162419816098156509/250000000000000000:ℚ) (5300898397340,5305963604327), powerIntervalFromScaled (713854382463497619/1000000000000000000:ℚ) (6089162565242,6093709643259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088)⟩,⟨powerIntervalFromScaled (75973311946906509/250000000000000000:ℚ) (1732692701876,1737269054392), powerIntervalFromScaled (362219546027597619/1000000000000000000:ℚ) (2243570653921,2248621855315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23812337055884,23909989711868)⟩,⟨powerIntervalFromScaled (214610795404506509/250000000000000000:ℚ) (7988098681061,7990799247559), powerIntervalFromScaled (932215428105597619/1000000000000000000:ℚ) (9018559521476,9019961492478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21647375772477,21726379255447), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21994783156777,22076712409527)⟩,⟨powerIntervalFromScaled (1036875318482997/1562500000000000:ℚ) (5468902085512,5473870818148), powerIntervalFromScaled (72899017922867399/100000000000000000:ℚ) (6280117248706,6284514911783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (491794639481747/1562500000000000:ℚ) (1824543489786,1829220254466), powerIntervalFromScaled (37423463251857399/100000000000000000:ℚ) (2353947617839,2359076835935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23812337055884,23909989711868), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513)⟩,⟨powerIntervalFromScaled (5500602076061363/6250000000000000:ℚ) (8286387075162,8288731214248), powerIntervalFromScaled (95527534562727399/100000000000000000:ℚ) (9348786740069,9349734081689)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21994783156777,22076712409527), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22345113926834,22430020002085)⟩,⟨powerIntervalFromScaled (338599577383018597/500000000000000000:ℚ) (5634633281558,5639499237860), powerIntervalFromScaled (743806331039945117/1000000000000000000:ℚ) (6468859730872,6473101128882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855)⟩,⟨powerIntervalFromScaled (162639505714418597/500000000000000000:ℚ) (1915085360532,1919854284926), powerIntervalFromScaled (385926910816945117/1000000000000000000:ℚ) (2462976576364,2468175203080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369)⟩,⟨powerIntervalFromScaled (450766947740268597/500000000000000000:ℚ) (8585136058595,8587107041582), powerIntervalFromScaled (978124202568345117/1000000000000000000:ℚ) (9679721797120,9680195947484)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22345113926834,22430020002085), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22521376399718,22607790114676)⟩,⟨powerIntervalFromScaled (350715231643595127/500000000000000000:ℚ) (5933840397890,5938502381213), powerIntervalFromScaled (74044950275053703/100000000000000000:ℚ) (6425940409441,6430218077668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431)⟩,⟨powerIntervalFromScaled (173219470099645127/500000000000000000:ℚ) (2101210125883,2106148564897), powerIntervalFromScaled (38100696622603703/100000000000000000:ℚ) (2416906020666,2422076224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369), powerIntervalFromScaled (158018406767/102789888000:ℚ) (24884301001369,24991540014650)⟩,⟨powerIntervalFromScaled (466855177127095127/500000000000000000:ℚ) (9039851868715,9041225067209), powerIntervalFromScaled (97882449274793703/100000000000000000:ℚ) (9689922708100,9690381999447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22521376399718,22607790114676), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22698370698736,22786304916814)⟩,⟨powerIntervalFromScaled (708100710579250969/1000000000000000000:ℚ) (6017071037326,6021672197911), powerIntervalFromScaled (74750119470343009/100000000000000000:ℚ) (6516206798269,6520407687716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (351572427123150969/1000000000000000000:ℚ) (2147191841404,2152168244406), powerIntervalFromScaled (38649475903263009/100000000000000000:ℚ) (2468311852023,2473513686030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (24884301001369,24991540014650), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977)⟩,⟨powerIntervalFromScaled (944393170744350969/1000000000000000000:ℚ) (9192475443493,9193640205002), powerIntervalFromScaled (98996050521973009/100000000000000000:ℚ) (9852599411383,9852819572845)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22698370698736,22786304916814), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22876097148239,22965564766062)⟩,⟨powerIntervalFromScaled (714689675986301351/1000000000000000000:ℚ) (6099651360234,6104190462324), powerIntervalFromScaled (754471801465642599/1000000000000000000:ℚ) (6605830904498,6609953701412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594)⟩,⟨powerIntervalFromScaled (356623921730201351/1000000000000000000:ℚ) (2192749374909,2197761929013), powerIntervalFromScaled (391900686418842599/1000000000000000000:ℚ) (2519288605126,2524520213540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25320073856220,25431273281773)⟩,⟨powerIntervalFromScaled (955021390513201351/1000000000000000000:ℚ) (9345129317440,9346081791449), powerIntervalFromScaled (1001042653036742599/1000000000000000000:ℚ) (10015325364384,10015348477775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22876097148239,22965564766062), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23054556071526,23145570018836)⟩,⟨powerIntervalFromScaled (11268705648528967/15625000000000000:ℚ) (6181563750794,6186039635504), powerIntervalFromScaled (380680552018731903/500000000000000000:ℚ) (6694794275374,6698837747406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278)⟩,⟨powerIntervalFromScaled (11299788388073559/31250000000000000:ℚ) (2237863704483,2242910653138), powerIntervalFromScaled (198612265990831903/500000000000000000:ℚ) (2569816593169,2575076181102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25320073856220,25431273281773), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535)⟩,⟨powerIntervalFromScaled (30174838509498559/31250000000000000:ℚ) (9497793682937,9498530107282), powerIntervalFromScaled (506035367803681903/500000000000000000:ℚ) (10177879008527,10178149450000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23054556071526,23145570018836), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23233747790853,23326321030416)⟩,⟨powerIntervalFromScaled (145524594304099779/200000000000000000:ℚ) (6262790898114,6267202482584), powerIntervalFromScaled (192042221515076023/250000000000000000:ℚ) (6783078761879,6787041757249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217)⟩,⟨powerIntervalFromScaled (73296030790699779/200000000000000000:ℚ) (2282516293109,2287595935488), powerIntervalFromScaled (100616520485101023/250000000000000000:ℚ) (2619876599094,2625162432176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25759845347792,25875077718844)⟩,⟨powerIntervalFromScaled (195222663434659779/200000000000000000:ℚ) (9650449000289,9650965700729), powerIntervalFromScaled (255761138725776023/250000000000000000:ℚ) (10340460405475,10340982136937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23233747790853,23326321030416), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23413672627442,23507818154954)⟩,⟨powerIntervalFromScaled (366983456370984469/500000000000000000:ℚ) (6343315790593,6347662067125), powerIntervalFromScaled (774894933754006023/1000000000000000000:ℚ) (6870666513207,6874547959863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (185642253706834469/500000000000000000:ℚ) (2326689073588,2331799763941), powerIntervalFromScaled (407625125074506023/1000000000000000000:ℚ) (2669449861575,2674760265295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25759845347792,25875077718844), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381)⟩,⟨powerIntervalFromScaled (493288334217934469/500000000000000000:ℚ) (9803075991199,9803369380991), powerIntervalFromScaled (1033963915396706023/1000000000000000000:ℚ) (10503049714813,10503826607249)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23413672627442,23507818154954), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23594330901484,23690061745480)⟩,⟨powerIntervalFromScaled (740228794156894793/1000000000000000000:ℚ) (6423121710509,6427401745710), powerIntervalFromScaled (781539035856210783/1000000000000000000:ℚ) (6957539971471,6961338876241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549)⟩,⟨powerIntervalFromScaled (376006100134594793/1000000000000000000:ℚ) (2370364434425,2375504581413), powerIntervalFromScaled (412701452663110783/1000000000000000000:ℚ) (2718518061877,2723851420898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26203619375424,26322957626944)⟩,⟨powerIntervalFromScaled (996984711610494793/1000000000000000000:ℚ) (9955655632520,9955722211987), powerIntervalFromScaled (1044828624002610783/1000000000000000000:ℚ) (10665627349416,10666663183291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23594330901484,23690061745480), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23775722932148,23873052153910)⟩,⟨powerIntervalFromScaled (746408426974667861/1000000000000000000:ℚ) (6502192228871,6506405162774), powerIntervalFromScaled (394050491782259147/500000000000000000:ℚ) (7043681866653,7047397314392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (380644745658267861/1000000000000000000:ℚ) (2413525206631,2418693272627), powerIntervalFromScaled (208847429213709147/500000000000000000:ℚ) (2767063311535,2772418068983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26203619375424,26322957626944), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458)⟩,⟨powerIntervalFromScaled (1007337274368667861/1000000000000000000:ℚ) (10108005506361,10108169150279), powerIntervalFromScaled (527819245009659147/500000000000000000:ℚ) (10828173969589,10829472435270)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23775722932148,23873052153910), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23957849037591,24056789731052)⟩,⟨powerIntervalFromScaled (376252812288345983/500000000000000000:ℚ) (6580511200467,6584656245663), powerIntervalFromScaled (158916114095937559/200000000000000000:ℚ) (7129075211759,7132706364485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999)⟩,⟨powerIntervalFromScaled (192600129841145983/500000000000000000:ℚ) (2456154651341,2461349151714), powerIntervalFromScaled (84521027694877559/200000000000000000:ℚ) (2815068140771,2820442797504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992)⟩,⟨powerIntervalFromScaled (508817093242495983/500000000000000000:ℚ) (10260200819759,10260598013926), powerIntervalFromScaled (213278665014737559/200000000000000000:ℚ) (10990670477463,10992235175631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23957849037591,24056789731052), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24140709534959,24241274826618)⟩,⟨powerIntervalFromScaled (18963005061708221/25000000000000000:ℚ) (6658062759155,6662139199907), powerIntervalFromScaled (50061099534530199/62500000000000000:ℚ) (7213703298192,7217249394223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9741811500288221/25000000000000000:ℚ) (2498236448209,2503455950584), powerIntervalFromScaled (26714505702680199/62500000000000000:ℚ) (2862515487617,2867908601475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992), powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771)⟩,⟨powerIntervalFromScaled (25696881994713221/25000000000000000:ℚ) (10412289945294,10412923930842), powerIntervalFromScaled (67318308941736449/62500000000000000:ℚ) (11153098011610,11154932453690)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24140709534959,24241274826618), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24324304740398,24426507789227)⟩,⟨powerIntervalFromScaled (382225989115310111/500000000000000000:ℚ) (6734831313323,6738838504682), powerIntervalFromScaled (403645924014921949/500000000000000000:ℚ) (7297549691305,7301010044382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438)⟩,⟨powerIntervalFromScaled (197030583255360111/500000000000000000:ℚ) (2539754684510,2544997808008), powerIntervalFromScaled (216087758725471949/500000000000000000:ℚ) (2909388687669,2914798872706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192)⟩,⟨powerIntervalFromScaled (519030194058160111/500000000000000000:ℚ) (10564254908273,10565128841047), powerIntervalFromScaled (543868580063171949/500000000000000000:ℚ) (11315437941867,11317545550450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24324304740398,24426507789227), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24508634969058,24612488966415)⟩,⟨powerIntervalFromScaled (192575192868900911/250000000000000000:ℚ) (6810801541574,6814738908485), powerIntervalFromScaled (81352313740547717/100000000000000000:ℚ) (7380598226156,7383972224571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (99591550264825911/250000000000000000:ℚ) (2580693844903,2585959259363), powerIntervalFromScaled (43683522004617717/100000000000000000:ℚ) (2955671464464,2961097390159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833)⟩,⟨powerIntervalFromScaled (262047336817150911/250000000000000000:ℚ) (10716077961114,10717194912124), powerIntervalFromScaled (109832579454727717/100000000000000000:ℚ) (11477671864372,11480055973648)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24508634969058,24612488966415), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24693700535105,24799218704638)⟩,⟨powerIntervalFromScaled (388033201900971569/500000000000000000:ℚ) (6885958388572,6889825424980), powerIntervalFromScaled (819671263369411979/1000000000000000000:ℚ) (7462833003420,7466120109127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499)⟩,⟨powerIntervalFromScaled (201293693753921569/500000000000000000:ℚ) (2621038801811,2626325226993), powerIntervalFromScaled (441411004155511979/1000000000000000000:ℚ) (3001347920386,3006788310843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472)⟩,⟨powerIntervalFromScaled (529130997482821569/500000000000000000:ℚ) (10867741578482,10869104534358), powerIntervalFromScaled (1108858666752811979/1000000000000000000:ℚ) (11639781596785,11642445452979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24693700535105,24799218704638), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24879501751720,24986697349286)⟩,⟨powerIntervalFromScaled (390874349376074663/500000000000000000:ℚ) (6960287061070,6964083329017), powerIntervalFromScaled (206434007690452633/250000000000000000:ℚ) (7544238385495,7547438133225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (203362275817274663/500000000000000000:ℚ) (2660774806360,2666081011132), powerIntervalFromScaled (111475669259827633/250000000000000000:ℚ) (3046402528124,3051856161252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098)⟩,⟨powerIntervalFromScaled (534139085402074663/500000000000000000:ℚ) (11019228452567,11020840316024), powerIntervalFromScaled (279833899810752633/250000000000000000:ℚ) (11801749173696,11804695935506)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24879501751720,24986697349286), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25066038931111,25174925244685)⟩,⟨powerIntervalFromScaled (787347481771093197/1000000000000000000:ℚ) (7033773024101,7037498152822), powerIntervalFromScaled (831717246526369129/1000000000000000000:ℚ) (7624798992748,7627910989112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866)⟩,⟨powerIntervalFromScaled (410777521104993197/1000000000000000000:ℚ) (2699887479862,2705212281375), powerIntervalFromScaled (450310048044469129/1000000000000000000:ℚ) (3090820122587,3096285829267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923)⟩,⟨powerIntervalFromScaled (1078237716218193197/1000000000000000000:ℚ) (11170521488609,11172385078901), powerIntervalFromScaled (1129756416550169129/1000000000000000000:ℚ) (11963556842205,11966789581242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25066038931111,25174925244685), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25253312384516,25363902734103)⟩,⟨powerIntervalFromScaled (396431290083248249/500000000000000000:ℚ) (7106401997336,7110055682347), powerIntervalFromScaled (837614719665359487/1000000000000000000:ℚ) (7704499699915,7707523622508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (207373062716098249/500000000000000000:ℚ) (2738362805794,2743705068638), powerIntervalFromScaled (454632928560659487/1000000000000000000:ℚ) (3134585893297,3140062556537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394)⟩,⟨powerIntervalFromScaled (544070237219448249/500000000000000000:ℚ) (11321603800540,11323721853928), powerIntervalFromScaled (1140120945194459487/1000000000000000000:ℚ) (12125187057658,12128708758894)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25253312384516,25363902734103), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25441322422215,25553630159762)⟩,⟨powerIntervalFromScaled (798293823069198739/1000000000000000000:ℚ) (7178159951575,7181741953761), powerIntervalFromScaled (843428261197638213/1000000000000000000:ℚ) (7783325632665,7786261229164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559)⟩,⟨powerIntervalFromScaled (418630195936998739/1000000000000000000:ℚ) (2776187122220,2781545757570), powerIntervalFromScaled (458871131977338213/1000000000000000000:ℚ) (3177685377196,3183171931271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210)⟩,⟨powerIntervalFromScaled (1097986290455898739/1000000000000000000:ℚ) (11472458706801,11474833877024), powerIntervalFromScaled (1150429013642438213/1000000000000000000:ℚ) (12286622479569,12290436041781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25441322422215,25553630159762), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25630069353528,25744107862841)⟩,⟨powerIntervalFromScaled (200910260349201279/250000000000000000:ℚ) (7249033105407,7252543250106), powerIntervalFromScaled (106144710514511823/125000000000000000:ℚ) (7861262164288,7864109251542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (105607391427976279/250000000000000000:ℚ) (2813347114679,2818721079425), powerIntervalFromScaled (57878059205261823/125000000000000000:ℚ) (3220104451854,3225599881435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331)⟩,⟨powerIntervalFromScaled (276943752745226279/250000000000000000:ℚ) (11623069726336,11625704585075), powerIntervalFromScaled (145085056533136823/125000000000000000:ℚ) (12447845967655,12451954203879)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25630069353528,25744107862841), powerIntervalFromScaled (107195010533/68526592000:ℚ) (25819553486828,25935336183484)⟩,⟨powerIntervalFromScaled (808904067816047203/1000000000000000000:ℚ) (7319007921984,7322446098060), powerIntervalFromScaled (427401401673644931/500000000000000000:ℚ) (7938294912517,7941053375638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212)⟩,⟨powerIntervalFromScaled (426144069584047203/1000000000000000000:ℚ) (2849829809457,2855218105326), powerIntervalFromScaled (233546385410044931/500000000000000000:ℚ) (3261829329053,3267332668322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992)⟩,⟨powerIntervalFromScaled (1117506484411647203/1000000000000000000:ℚ) (11773420574709,11776317612059), powerIntervalFromScaled (585437546649044931/500000000000000000:ℚ) (12608840578042,12613246216023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (25819553486828,25935336183484), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26009775129546,26127315460806)⟩,⟨powerIntervalFromScaled (814082736708335179/1000000000000000000:ℚ) (7388071105946,7391437264867), powerIntervalFromScaled (430181717856181303/500000000000000000:ℚ) (8014409736488,8017079527930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (429773544080135179/1000000000000000000:ℚ) (2885622567245,2891024239910), powerIntervalFromScaled (235537921327831303/500000000000000000:ℚ) (3302846548727,3308356880488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715)⟩,⟨powerIntervalFromScaled (1127180560796835179/1000000000000000000:ℚ) (11923495160364,11926656785311), powerIntervalFromScaled (590506385401631303/500000000000000000:ℚ) (12769589559590,12774295242240)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26009775129546,26127315460806), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26200734588174,26320046032902)⟩,⟨powerIntervalFromScaled (819176884134961131/1000000000000000000:ℚ) (7456209600457,7459503755366), powerIntervalFromScaled (865839399889023367/1000000000000000000:ℚ) (8089592733816,8092173872461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348)⟩,⟨powerIntervalFromScaled (433317827392361131/1000000000000000000:ℚ) (2920713077164,2926127215339), powerIntervalFromScaled (474973510133623367/1000000000000000000:ℚ) (3343142973223,3348659427993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320)⟩,⟨powerIntervalFromScaled (1136797091802561131/1000000000000000000:ℚ) (12073277581032,12076706121927), powerIntervalFromScaled (1191093320630823367/1000000000000000000:ℚ) (12930076350359,12935084636215)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26200734588174,26320046032902), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26392432168273,26513528236849)⟩,⟨powerIntervalFromScaled (824186347803906661/1000000000000000000:ℚ) (7523410584373,7526632809156), powerIntervalFromScaled (871230516374202611/1000000000000000000:ℚ) (8163830237781,8166322808012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (436776759345406661/1000000000000000000:ℚ) (2955089351121,2960515085651), powerIntervalFromScaled (478785596042902611/1000000000000000000:ℚ) (3382705781889,3388227536987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941)⟩,⟨powerIntervalFromScaled (1146355930679406661/1000000000000000000:ℚ) (12222752120253,12226449825286), powerIntervalFromScaled (1201116580383402611/1000000000000000000:ℚ) (13090284574195,13095597937878)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26392432168273,26513528236849), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26584868174481,26707762408719)⟩,⟨powerIntervalFromScaled (1036388708796861/1250000000000000:ℚ) (7589661469520,7592811897867), powerIntervalFromScaled (876536607448813563/1000000000000000000:ℚ) (8237108814648,8239512965420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641)⟩,⟨powerIntervalFromScaled (17193366459523/39062500000000:ℚ) (2988739718480,2994176221420), powerIntervalFromScaled (482511924941013563/1000000000000000000:ℚ) (3421522465948,3427048744569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033)⟩,⟨powerIntervalFromScaled (1444821165288361/1250000000000000:ℚ) (12371903244022,12375872281706), powerIntervalFromScaled (1211082389380213563/1000000000000000000:ℚ) (13250198037429,13255818870106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26584868174481,26707762408719), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26778042910516,26902748883578)⟩,⟨powerIntervalFromScaled (16679011654827183/20000000000000000:ℚ) (7654949898088,7658028722555), powerIntervalFromScaled (881757497142242741/1000000000000000000:ℚ) (8309415261067,8311731204977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345)⟩,⟨powerIntervalFromScaled (8868758728829183/20000000000000000:ℚ) (3021652821052,3027099304732), powerIntervalFromScaled (486152323118942741/1000000000000000000:ℚ) (3459580823651,3465110893936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387)⟩,⟨powerIntervalFromScaled (23305999055637183/20000000000000000:ℚ) (12520715597562,12524958057208), powerIntervalFromScaled (1220990588623142741/1000000000000000000:ℚ) (13409800725700,13415731335549)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26778042910516,26902748883578), powerIntervalFromScaled (109425798659/68526592000:ℚ) (26971956679184,27098487995499)⟩,⟨powerIntervalFromScaled (838705037373792409/1000000000000000000:ℚ) (7719263740130,7722271211198), powerIntervalFromScaled (44344650559968409/50000000000000000:ℚ) (8380736601607,8382964613958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184)⟩,⟨powerIntervalFromScaled (446639869110792409/1000000000000000000:ℚ) (3053817608343,3059273324432), powerIntervalFromScaled (24485330928393409/50000000000000000:ℚ) (3496868955696,3502402129790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142)⟩,⟨powerIntervalFromScaled (1174684850150292409/1000000000000000000:ℚ) (12669174002191,12673691894397), powerIntervalFromScaled (61542051038183409/50000000000000000:ℚ) (13569076800880,13575319413556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (26971956679184,27098487995499), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27166609782383,27294980077564)⟩,⟨powerIntervalFromScaled (210843543728981493/250000000000000000:ℚ) (7782591091158,7785527516284), powerIntervalFromScaled (891942977046815963/1000000000000000000:ℚ) (8451060086356,8453200504219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (112438956353331493/250000000000000000:ℚ) (3085223333093,3090687571650), powerIntervalFromScaled (493174640946315963/1000000000000000000:ℚ) (3533375260902,3538910894003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794)⟩,⟨powerIntervalFromScaled (296002870903981493/250000000000000000:ℚ) (12817263452307,12822058709433), powerIntervalFromScaled (1240633530069815963/1000000000000000000:ℚ) (13728010598094,13734567357197)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27166609782383,27294980077564), powerIntervalFromScaled (110169394701/68526592000:ℚ) (27362002521109,27492225461872)⟩,⟨powerIntervalFromScaled (847957840843291067/1000000000000000000:ℚ) (7844920269845,7847786012516), powerIntervalFromScaled (896907223761959363/1000000000000000000:ℚ) (8520373188653,8522426409922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737)⟩,⟨powerIntervalFromScaled (452785652871491067/1000000000000000000:ℚ) (3115859547063,3121331635578), powerIntervalFromScaled (496556221548459363/1000000000000000000:ℚ) (3569088432109,3574625921511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210)⟩,⟨powerIntervalFromScaled (1193279713893491067/1000000000000000000:ℚ) (12964969112472,12970043589131), powerIntervalFromScaled (1250367962395759363/1000000000000000000:ℚ) (13886586622862,13893459590408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (27362002521109,27492225461872), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27558135195464,27690224479548)⟩,⟨powerIntervalFromScaled (42622794104882833/50000000000000000:ℚ) (7906239815823,7909035294601), powerIntervalFromScaled (450892791020839839/500000000000000000:ℚ) (8588663602888,8590630085334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868)⟩,⟨powerIntervalFromScaled (22786460023012833/50000000000000000:ℚ) (3145716097058,3151195399489), powerIntervalFromScaled (249925596636839839/500000000000000000:ℚ) (3603997452318,3609536236446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637)⟩,⟨powerIntervalFromScaled (60124470155247833/50000000000000000:ℚ) (13112276314597,13117631788138), powerIntervalFromScaled (630022082575289839/500000000000000000:ℚ) (14044789548312,14051980705202)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27558135195464,27690224479548), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27952621547020,28088484734639)⟩,⟨powerIntervalFromScaled (210376798651058097/250000000000000000:ℚ) (7757249405902,7760214354770), powerIntervalFromScaled (926528611561293063/1000000000000000000:ℚ) (8937708991024,8939219526406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (110806341531133097/250000000000000000:ℚ) (3019521327787,3024967181507), powerIntervalFromScaled (521425297098093063/1000000000000000000:ℚ) (3835236440378,3840771178692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491)⟩,⟨powerIntervalFromScaled (299069865574183097/250000000000000000:ℚ) (13012891107087,13018056721731), powerIntervalFromScaled (1294465926746493063/1000000000000000000:ℚ) (14612190620975,14620544899661)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27952621547020,28088484734639), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28350071220165,28489763472512)⟩,⟨powerIntervalFromScaled (106219170217842259/125000000000000000:ℚ) (7869379355846,7872217157772), powerIntervalFromScaled (187201068240120247/200000000000000000:ℚ) (9072570842214,9073899680492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996)⟩,⟨powerIntervalFromScaled (56044911007742259/125000000000000000:ℚ) (3071134897889,3076595373121), powerIntervalFromScaled (105546049069800247/200000000000000000:ℚ) (3903680294782,3909209752988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391)⟩,⟨powerIntervalFromScaled (151760559897992259/125000000000000000:ℚ) (13298491641923,13304205904266), powerIntervalFromScaled (262746444577700247/200000000000000000:ℚ) (14932890213152,14941916700661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28350071220165,28489763472512), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28750486584038,28894063307597)⟩,⟨powerIntervalFromScaled (857653935984744223/1000000000000000000:ℚ) (7977292590826,7980005759094), powerIntervalFromScaled (37805440106611037/40000000000000000:ℚ) (9203118576259,9204268659748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (453145028305144223/1000000000000000000:ℚ) (3119499817199,3124972808240), powerIntervalFromScaled (21347451473731037/40000000000000000:ℚ) (3968691902238,3974214672493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177)⟩,⟨powerIntervalFromScaled (1231652478093744223/1000000000000000000:ℚ) (13582224385004,13588492878819), powerIntervalFromScaled (53310536668931037/40000000000000000:ℚ) (15251851792437,15261557163895)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28750486584038,28894063307597), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29153869993981,29301386839272)⟩,⟨powerIntervalFromScaled (6759435661661657/7812500000000000:ℚ) (8080909137401,8083500569227), powerIntervalFromScaled (476959653908092781/500000000000000000:ℚ) (9329262607121,9330237321658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452)⟩,⟨powerIntervalFromScaled (7149710154788939/15625000000000000:ℚ) (3164550275585,3170033909069), powerIntervalFromScaled (269646075167092781/500000000000000000:ℚ) (4030194745288,4035709713114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841)⟩,⟨powerIntervalFromScaled (39030700790337253/31250000000000000:ℚ) (13863980423136,13870808144949), powerIntervalFromScaled (675779175286542781/500000000000000000:ℚ) (15568959502042,15579349799158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29153869993981,29301386839272), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29560223791707,29711736652043)⟩,⟨powerIntervalFromScaled (174482743103599813/200000000000000000:ℚ) (8180152355875,8182625316759), powerIntervalFromScaled (192470798265292539/200000000000000000:ℚ) (9450916648120,9451719807600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502)⟩,⟨powerIntervalFromScaled (92333487201099813/200000000000000000:ℚ) (3206224876395,3211717495014), powerIntervalFromScaled (108909317434472539/200000000000000000:ℚ) (4088116534993,4093622863086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859)⟩,⟨powerIntervalFromScaled (253214661286419813/200000000000000000:ℚ) (14143653230318,14151044597310), powerIntervalFromScaled (274023177721612539/200000000000000000:ℚ) (15884099873533,15895180512285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29560223791707,29711736652043), powerIntervalFromScaled (57501384487/34263296000:ℚ) (29969550305471,30125115315731)⟩,⟨powerIntervalFromScaled (879270675708992689/1000000000000000000:ℚ) (8274948893143,8277307001137), powerIntervalFromScaled (970438809894582257/1000000000000000000:ℚ) (9567997663609,9568633494422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017)⟩,⟨powerIntervalFromScaled (465401889140692689/1000000000000000000:ℚ) (3244466565398,3249966711428), powerIntervalFromScaled (549448370523182257/1000000000000000000:ℚ) (4142389138470,4147886250325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522)⟩,⟨powerIntervalFromScaled (1282924125888992689/1000000000000000000:ℚ) (14421138600099,14429097458025), powerIntervalFromScaled (1388434916073682257/1000000000000000000:ℚ) (16197161760396,16208937538749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (29969550305471,30125115315731), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30381851850230,30541525385645)⟩,⟨powerIntervalFromScaled (442888775726713277/500000000000000000:ℚ) (8365228639853,8367475849735), powerIntervalFromScaled (978172541497313283/1000000000000000000:ℚ) (9680425824726,9680898950096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (234391865297763277/500000000000000000:ℚ) (3279222569907,3284728968556), powerIntervalFromScaled (553996294624213283/1000000000000000000:ℚ) (4192948515268,4198436078624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256)⟩,⟨powerIntervalFromScaled (649766953051463277/500000000000000000:ℚ) (14696334581997,14704864213132), powerIntervalFromScaled (1406514338558413283/1000000000000000000:ℚ) (16508036275530,16520511381185)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30381851850230,30541525385645), powerIntervalFromScaled (1172335571/685265920:ℚ) (31215389227047,31383449893895)⟩,⟨powerIntervalFromScaled (13378263712002643/15625000000000000:ℚ) (7957519484251,7960255654398), powerIntervalFromScaled (1027802033792643939/1000000000000000000:ℚ) (10411199642339,10411831918376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928)⟩,⟨powerIntervalFromScaled (13627734690402161/31250000000000000:ℚ) (2948229030359,2953652498959), powerIntervalFromScaled (597245919095943939/1000000000000000000:ℚ) (4683441214993,4688790110193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207)⟩,⟨powerIntervalFromScaled (20002770270133893/15625000000000000:ℚ) (14375788686909,14383654243473), powerIntervalFromScaled (1477170164423843939/1000000000000000000:ℚ) (17740888882691,17756222862316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31215389227047,31383449893895), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (433079461352237231/500000000000000000:ℚ) (8093986609001,8096562533987), powerIntervalFromScaled (521055697580475983/500000000000000000:ℚ) (10624892420554,10625863021440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (219887491851987231/500000000000000000:ℚ) (2984991035371,2990426367045), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (655439705879937231/500000000000000000:ℚ) (14885263210441,14894189205307), powerIntervalFromScaled (756476647930725983/500000000000000000:ℚ) (18375985917326,18392843734283)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T8Pack4Fast.wy smallRowParametersB2T8Pack4Fast.wz smallRowParametersB2T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7898293273129/8000000000000:ℚ),(3339733273129/8000000000000:ℚ),(1161/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977)⟩,⟨powerIntervalFromScaled (15971377407137231/500000000000000000:ℚ) (62934333300,63416135150), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (44982853/535364000:ℚ) (51164340841,52447332557)⟩,⟨powerIntervalFromScaled (2558217041937231/500000000000000000:ℚ) (4249047839,4298977936), powerIntervalFromScaled (310228034622494931/500000000000000000:ℚ) (4953740180671,4958979069387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977), powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288)⟩,⟨powerIntervalFromScaled (128057879311626279/250000000000000000:ℚ) (3736131014326,3741670131869), powerIntervalFromScaled (225630939942642783/250000000000000000:ℚ) (8599012302984,8600965569705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (117354553479626279/250000000000000000:ℚ) (3285756521096,3291264033117), powerIntervalFromScaled (217514707257917783/250000000000000000:ℚ) (8147677224450,8150189152579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (51164340841,52447332557), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (122474974168701279/250000000000000000:ℚ) (3498900307770,3504433633707), powerIntervalFromScaled (218826271557142783/250000000000000000:ℚ) (8220082470477,8222507253289)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288), powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210)⟩,⟨powerIntervalFromScaled (209613307561376071/250000000000000000:ℚ) (7715853204223,7718864479413), powerIntervalFromScaled (197101788761559081/200000000000000000:ℚ) (9787466144650,9787782538280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (190365893045876071/250000000000000000:ℚ) (6696120349943,6700162626068), powerIntervalFromScaled (188656086122779081/200000000000000000:ℚ) (9176539734292,9177726438225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (5106487/16730125:ℚ) (798448823711,807980454310)⟩,⟨powerIntervalFromScaled (196867587908876071/250000000000000000:ℚ) (7035388505652,7039112057471), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210), powerIntervalFromScaled (1433642201/6424368000:ℚ) (409769924953,415962305405)⟩,⟨powerIntervalFromScaled (945120745137583611/1000000000000000000:ℚ) (9202899930047,9204050315259), powerIntervalFromScaled (982383826969307863/1000000000000000000:ℚ) (9741823627701,9742207068744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475)⟩,⟨powerIntervalFromScaled (860269969730583611/1000000000000000000:ℚ) (8013128436641,8015799729782), powerIntervalFromScaled (906025160068307863/1000000000000000000:ℚ) (8648153682866,8650043938902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (798448823711,807980454310), powerIntervalFromScaled (144618763/428291200:ℚ) (990088683215,1000896663693)⟩,⟨powerIntervalFromScaled (886627309308783611/1000000000000000000:ℚ) (8377041778528,8379274368671), powerIntervalFromScaled (931864158790507863/1000000000000000000:ℚ) (9013558701318,9014967419018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (409769924953,415962305405), powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084)⟩,⟨powerIntervalFromScaled (955000203391833143/1000000000000000000:ℚ) (9344824204496,9345777106568), powerIntervalFromScaled (775032254505507/781250000000000:ℚ) (9883091918064,9883266805295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (862615738677933143/1000000000000000000:ℚ) (8045305794610,8047939282389), powerIntervalFromScaled (1418435453765389/1562500000000000:ℚ) (8673079010881,8674937146291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (990088683215,1000896663693), powerIntervalFromScaled (396278647/1070728000:ℚ) (1203718180381,1215742516180)⟩,⟨powerIntervalFromScaled (888889661582233143/1000000000000000000:ℚ) (8408518515428,8410712028363), powerIntervalFromScaled (2918779406065153/3125000000000000:ℚ) (9044113273023,9045480703993)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084), powerIntervalFromScaled (3492455713/12848736000:ℚ) (623729333102,631907432788)⟩,⟨powerIntervalFromScaled (968719931020391117/1000000000000000000:ℚ) (9543066910828,9543738553217), powerIntervalFromScaled (494052188675327073/500000000000000000:ℚ) (9825424544323,9825684934620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895)⟩,⟨powerIntervalFromScaled (872697365909691117/1000000000000000000:ℚ) (8184066838124,8186535088880), powerIntervalFromScaled (448147782482927073/500000000000000000:ℚ) (8511823128156,8513887151446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1203718180381,1215742516180), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1318862373900,1331465743582)⟩,⟨powerIntervalFromScaled (898764099940991117/1000000000000000000:ℚ) (8546346343330,8548366671466), powerIntervalFromScaled (461222395427927073/500000000000000000:ℚ) (8879792702718,8881380331797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (623729333102,631907432788), powerIntervalFromScaled (74016923/256974720:ℚ) (705681174518,714519565809)⟩,⟨powerIntervalFromScaled (485163814062222933/500000000000000000:ℚ) (9566384444023,9567022595089), powerIntervalFromScaled (989676143531097991/1000000000000000000:ℚ) (9848434619061,9848660953268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (435377802065222933/500000000000000000:ℚ) (8157281808485,8159782232200), powerIntervalFromScaled (894209786857597991/1000000000000000000:ℚ) (8482687817252,8484788552663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1318862373900,1331465743582), powerIntervalFromScaled (862020773/2141456000:ℚ) (1439601422525,1452761029619)⟩,⟨powerIntervalFromScaled (448251740871722933/500000000000000000:ℚ) (8514729180086,8516789533360), powerIntervalFromScaled (920162839451297991/1000000000000000000:ℚ) (8847482922947,8849113313875)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (705681174518,714519565809), powerIntervalFromScaled (3909236587/12848736000:ℚ) (793018281210,802510796040)⟩,⟨powerIntervalFromScaled (97083237197545097/100000000000000000:ℚ) (9573708851130,9574336464404), powerIntervalFromScaled (24753788242140297/25000000000000000:ℚ) (9855397493446,9855613506314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965)⟩,⟨powerIntervalFromScaled (86780145188295097/100000000000000000:ℚ) (8116585693914,8119134746815), powerIntervalFromScaled (22277859309377797/25000000000000000:ℚ) (8439508409555,8441663276676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1439601422525,1452761029619), powerIntervalFromScaled (71740201/171316480:ℚ) (1565965325407,1579655947385)⟩,⟨powerIntervalFromScaled (89311785684095097/100000000000000000:ℚ) (8467447904441,8469567783120), powerIntervalFromScaled (22918987622122797/25000000000000000:ℚ) (8799365853873,8801059598675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (793018281210,802510796040), powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093)⟩,⟨powerIntervalFromScaled (970234269049529061/1000000000000000000:ℚ) (9565029894617,9565669993581), powerIntervalFromScaled (989530653387934071/1000000000000000000:ℚ) (9846303972809,9846533463878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (863836808380029061/1000000000000000000:ℚ) (8062071788267,8064685500886), powerIntervalFromScaled (887011513903434071/1000000000000000000:ℚ) (8382384656366,8384610626030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1565965325407,1579655947385), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (888608219796929061/1000000000000000000:ℚ) (8404600677142,8406799063592), powerIntervalFromScaled (912235948968234071/1000000000000000000:ℚ) (8735541194481,8737318364270)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093), powerIntervalFromScaled (4326017461/12848736000:ℚ) (984000561926,994770889552)⟩,⟨powerIntervalFromScaled (242133443053377167/250000000000000000:ℚ) (9540368100467,9541043613674), powerIntervalFromScaled (987814044841363523/1000000000000000000:ℚ) (9821176071901,9821442741305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577)⟩,⟨powerIntervalFromScaled (214715951327752167/250000000000000000:ℚ) (7993859636445,7996553475692), powerIntervalFromScaled (881903678870263523/1000000000000000000:ℚ) (8311442710854,8313756167804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (1932431983/4282912000:ℚ) (1835682592991,1850350232608)⟩,⟨powerIntervalFromScaled (220743959476977167/250000000000000000:ℚ) (8326317735220,8328612923083), powerIntervalFromScaled (906593655894563523/1000000000000000000:ℚ) (8656140861765,8658020836670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (984000561926,994770889552), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882)⟩,⟨powerIntervalFromScaled (96573168641850471/100000000000000000:ℚ) (9499774840001,9500508436260), powerIntervalFromScaled (492501327176584799/500000000000000000:ℚ) (9780067116341,9780394400670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101)⟩,⟨powerIntervalFromScaled (85288482489660471/100000000000000000:ℚ) (7912095366158,7914884097792), powerIntervalFromScaled (437896816401984799/500000000000000000:ℚ) (8226835499081,8229252105101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1932431983/4282912000:ℚ) (1835682592991,1850350232608), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1979091071917,1994200207802)⟩,⟨powerIntervalFromScaled (87622226592650471/100000000000000000:ℚ) (8232761826126,8235171249488), powerIntervalFromScaled (449917225623334799/500000000000000000:ℚ) (8561329447141,8563330746276)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722)⟩,⟨powerIntervalFromScaled (950290312036382431/1000000000000000000:ℚ) (9277076996216,9278124573471), powerIntervalFromScaled (987026183347191743/1000000000000000000:ℚ) (9809650162671,9809933853093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (831382359152782431/1000000000000000000:ℚ) (7620281172459,7623398123888), powerIntervalFromScaled (874612783529191743/1000000000000000000:ℚ) (8210516028344,8212952380248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1979091071917,1994200207802), powerIntervalFromScaled (107041121/214145600:ℚ) (2283139146307,2299026437919)⟩,⟨powerIntervalFromScaled (852821836216682431/1000000000000000000:ℚ) (7911235412990,7914025135926), powerIntervalFromScaled (897888842628091743/1000000000000000000:ℚ) (8534100478099,8536136329545)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722), powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665)⟩,⟨powerIntervalFromScaled (182214485204066319/200000000000000000:ℚ) (8719148678052,8720947161538), powerIntervalFromScaled (983066282275574469/1000000000000000000:ℚ) (9751785091200,9752153926527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (156249988645226319/200000000000000000:ℚ) (6953752730872,6957555268193), powerIntervalFromScaled (864533305208774469/1000000000000000000:ℚ) (8071640101810,8074242505296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2283139146307,2299026437919), powerIntervalFromScaled (151167271/267682000:ℚ) (2960848781643,2977815878413)⟩,⟨powerIntervalFromScaled (159495600629106319/200000000000000000:ℚ) (7167366541069,7170959394532), powerIntervalFromScaled (885929622499474469/1000000000000000000:ℚ) (8367342304077,8369586899965)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (472483418272312769/500000000000000000:ℚ) (9200694454109,9201847882349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2960848781643,2977815878413), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (415802560917962769/500000000000000000:ℚ) (7623286271619,7626399927556)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834)⟩,⟨powerIntervalFromScaled (2188122218583/5000000000000:ℚ) (2963533632189,2968962122915), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315)⟩,⟨powerIntervalFromScaled (558703932537/2000000000000:ℚ) (1530743943571,1535073136907), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (2227486723593/10000000000000:ℚ) (1096934633905,1100588680184), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174563125886873929/250000000000000000:ℚ) (5894317054694,5899007307404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (134857870150998929/250000000000000000:ℚ) (4031727217491,4037241972782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120649135953648929/250000000000000000:ℚ) (3422405576919,3427931950715)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133775086410017783/250000000000000000:ℚ) (3984177170200,3989698110157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (155581555554742783/250000000000000000:ℚ) (4975730245690,4980959192311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224093652480542783/250000000000000000:ℚ) (8512927901718,8514990529980)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296774471488794931/500000000000000000:ℚ) (4640838029739,4646202156626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (23734149102944223/1000000000000000000:ℚ) (40648122442,40986260733), powerIntervalFromScaled (320793882421544931/500000000000000000:ℚ) (5204022034504,5209139247467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (429021187/267682000:ℚ) (27183307122314,27311835475017)⟩,⟨powerIntervalFromScaled (295521487839344223/1000000000000000000:ℚ) (1662903032407,1667398205212), powerIntervalFromScaled (496226366250294931/500000000000000000:ℚ) (9889124981842,9889290894623)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25429596209071,25541796638994)⟩,⟨powerIntervalFromScaled (105924000382413277/500000000000000000:ℚ) (1018852550082,1022360086940), powerIntervalFromScaled (288980143894192781/500000000000000000:ℚ) (4462577114048,4467998529319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (129734641243063277/500000000000000000:ℚ) (1373129189709,1377237795404), powerIntervalFromScaled (301547593356142781/500000000000000000:ℚ) (4751101275661,4756424784779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27183307122314,27311835475017), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29568952594916,29720551586081)⟩,⟨powerIntervalFromScaled (303576616568863277/500000000000000000:ℚ) (4798224176491,4803529147604), powerIntervalFromScaled (497917891248542781/500000000000000000:ℚ) (9938775523141,9938867368807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25429596209071,25541796638994), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (143789810453437231/500000000000000000:ℚ) (1597553191271,1601968350760), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (156243023754137231/500000000000000000:ℚ) (1805274271157,1809930559933), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29568952594916,29720551586081), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (350757629745687231/500000000000000000:ℚ) (5934896142237,5939557364991), powerIntervalFromScaled (1113210077968743939/1000000000000000000:ℚ) (11706965170135,11709745964307)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171110917402662769/500000000000000000:ℚ) (2063676142396,2068582470200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (221487453/428291200:ℚ) (2454648171500,2470888528121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206972787016294931/500000000000000000:ℚ) (2730587476638,2735926276777)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4336388380887,4353432305323)⟩,⟨powerIntervalFromScaled (19886392160751279/250000000000000000:ℚ) (241011978530,242366875138), powerIntervalFromScaled (372800078054042599/1000000000000000000:ℚ) (2340679921822,2345800181525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242)⟩,⟨powerIntervalFromScaled (73754097687776279/250000000000000000:ℚ) (1658721877060,1663212048029), powerIntervalFromScaled (569262816408242599/1000000000000000000:ℚ) (4364096393298,4369544890644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2454648171500,2470888528121), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3416134065558,3433403797263)⟩,⟨powerIntervalFromScaled (42887104862251279/250000000000000000:ℚ) (746875789904,749797291195), powerIntervalFromScaled (467830507709442599/1000000000000000000:ℚ) (3269414057261,3274918747764)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4336388380887,4353432305323), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4847076526338,4863584847858)⟩,⟨powerIntervalFromScaled (224984585821650969/1000000000000000000:ℚ) (1113177567977,1116861018338), powerIntervalFromScaled (362957618830097619/1000000000000000000:ℚ) (2250301883303,2255358072619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018)⟩,⟨powerIntervalFromScaled (448073407405650969/1000000000000000000:ℚ) (3068253449111,3073713142677), powerIntervalFromScaled (578289404746597619/1000000000000000000:ℚ) (4466317488192,4471737809960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3416134065558,3433403797263), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3960371222365,3977630709460)⟩,⟨powerIntervalFromScaled (313579999661450969/1000000000000000000:ℚ) (1814582945429,1819249164291), powerIntervalFromScaled (454983050362997619/1000000000000000000:ℚ) (3138139227361,3143616739620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4847076526338,4863584847858), powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463)⟩,⟨powerIntervalFromScaled (993426749173801/3906250000000000:ℚ) (1333192030498,1337240529906), powerIntervalFromScaled (96338175084767783/250000000000000000:ℚ) (2457585287548,2462780655624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (15120982960656033/31250000000000000:ℚ) (3435719812142,3441247579334), powerIntervalFromScaled (152110702974342783/250000000000000000:ℚ) (4813230221537,4818529142859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3960371222365,3977630709460), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (2642613326225727/7812500000000000:ℚ) (2028563842049,2033439199993), powerIntervalFromScaled (118505807684092783/250000000000000000:ℚ) (3333303982313,3338819009847)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5669901662524,5685025919181)⟩,⟨powerIntervalFromScaled (74941451287101071/250000000000000000:ℚ) (1698170099812,1702706835620), powerIntervalFromScaled (22771711071408849/62500000000000000:ℚ) (2262994016875,2268059528804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102)⟩,⟨powerIntervalFromScaled (133028437739076071/250000000000000000:ℚ) (3951493877537,3957018573966), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4857187478985,4873682556352)⟩,⟨powerIntervalFromScaled (95225035357826071/250000000000000000:ℚ) (2415908805381,2421078379177), powerIntervalFromScaled (28025221571215099/62500000000000000:ℚ) (3071581051382,3077041647280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5669901662524,5685025919181), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551)⟩,⟨powerIntervalFromScaled (19003117458948397/62500000000000000:ℚ) (1734007173680,1738585014018), powerIntervalFromScaled (366846626164318553/1000000000000000000:ℚ) (2285876187308,2290958236197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (33680973404754647/62500000000000000:ℚ) (4025833890744,4031349458569), powerIntervalFromScaled (599406343263018553/1000000000000000000:ℚ) (4708395191544,4713734894018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4857187478985,4873682556352), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5177762754369,5193787810537)⟩,⟨powerIntervalFromScaled (23878935046535897/62500000000000000:ℚ) (2426770880100,2431947280170), powerIntervalFromScaled (448118044518218553/1000000000000000000:ℚ) (3068703298455,3074163114323)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410)⟩,⟨powerIntervalFromScaled (30518894831459091/100000000000000000:ℚ) (1743575987737,1748164613649), powerIntervalFromScaled (366201746941763913/1000000000000000000:ℚ) (2279964858176,2285042668126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (54223401733939091/100000000000000000:ℚ) (4062591503731,4068101792399), powerIntervalFromScaled (601328432147863913/1000000000000000000:ℚ) (4730631972345,4735963315417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5177762754369,5193787810537), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5509227922658,5524669167835)⟩,⟨powerIntervalFromScaled (37976069047209091/100000000000000000:ℚ) (2405280180140,2410443003196), powerIntervalFromScaled (444367372247063913/1000000000000000000:ℚ) (3030978155273,3036427368453)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6408065238156,6421467809849)⟩,⟨powerIntervalFromScaled (63699782173451407/200000000000000000:ℚ) (1856628060059,1861338239934), powerIntervalFromScaled (349751829568971391/1000000000000000000:ℚ) (2130847873433,2135810953864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523)⟩,⟨powerIntervalFromScaled (111306211279971407/200000000000000000:ℚ) (4221212707170,4226694532226), powerIntervalFromScaled (587146270480771391/1000000000000000000:ℚ) (4567350867879,4572739882527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5509227922658,5524669167835), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5679057171258,5694162717021)⟩,⟨powerIntervalFromScaled (78245884030011407/200000000000000000:ℚ) (2512940561193,2518168547159), powerIntervalFromScaled (424488703194071391/1000000000000000000:ℚ) (2833552710518,2838934699825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6408065238156,6421467809849), powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171)⟩,⟨powerIntervalFromScaled (316528256348269759/1000000000000000000:ℚ) (1839746550676,1844439253962), powerIntervalFromScaled (69457279530819081/200000000000000000:ℚ) (2108778974166,2113723765581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (555472032112069759/1000000000000000000:ℚ) (4209396517154,4214880775920), powerIntervalFromScaled (117140345359539081/200000000000000000:ℚ) (4550823058403,4556217426508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5679057171258,5694162717021), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5851624309089,5866364370572)⟩,⟨powerIntervalFromScaled (387336880508169759/1000000000000000000:ℚ) (2476230899186,2481437461713), powerIntervalFromScaled (84037440868779081/200000000000000000:ℚ) (2791396393932,2796761393426)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6716775936119,6729337532342)⟩,⟨powerIntervalFromScaled (313783222443883611/1000000000000000000:ℚ) (1816313901172,1820981958599), powerIntervalFromScaled (68809057972441793/200000000000000000:ℚ) (2079879034382,2084799349176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786)⟩,⟨powerIntervalFromScaled (553562909299483611/1000000000000000000:ℚ) (4188122091430,4193610606065), powerIntervalFromScaled (116681154844781793/200000000000000000:ℚ) (4524593371292,4529996049861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5851624309089,5866364370572), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6026934342884,6041278699492)⟩,⟨powerIntervalFromScaled (382589105728883611/1000000000000000000:ℚ) (2431690811009,2436870278904), powerIntervalFromScaled (83005719873561793/200000000000000000:ℚ) (2741108015407,2746451492874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6716775936119,6729337532342), powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799)⟩,⟨powerIntervalFromScaled (310266412358431331/1000000000000000000:ℚ) (1786434145145,1791070114448), powerIntervalFromScaled (340031447549707863/1000000000000000000:ℚ) (2044266540005,2049155860297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (550806023379031331/1000000000000000000:ℚ) (4157461606959,4162955968892), powerIntervalFromScaled (580261056321007863/1000000000000000000:ℚ) (4488746086515,4494159752545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6026934342884,6041278699492), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6204992218949,6218910218984)⟩,⟨powerIntervalFromScaled (376988498639931331/1000000000000000000:ℚ) (2379484418244,2384630562477), powerIntervalFromScaled (409015606873207863/1000000000000000000:ℚ) (2682861872996,2688178684990)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7033203082633,7044833747951)⟩,⟨powerIntervalFromScaled (305980538405133143/1000000000000000000:ℚ) (1750235717869,1754831803639), powerIntervalFromScaled (20952996185494113/62500000000000000:ℚ) (2002083605402,2006935002539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241)⟩,⟨powerIntervalFromScaled (547203823776133143/1000000000000000000:ℚ) (4117509018991,4123010489487), powerIntervalFromScaled (36016896814200363/62500000000000000:ℚ) (4443386994447,4448813945722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6204992218949,6218910218984), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6385802824711,6399263389891)⟩,⟨powerIntervalFromScaled (370537574211133143/1000000000000000000:ℚ) (2319803726483,2324909660986), powerIntervalFromScaled (25134442234187863/62500000000000000:ℚ) (2616859363740,2622143656026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7033203082633,7044833747951), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662)⟩,⟨powerIntervalFromScaled (60185686172632937/200000000000000000:ℚ) (1707871950038,1712419925183), powerIntervalFromScaled (257576539061757/781250000000000:ℚ) (1953496459208,1958302514904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (108551776522732937/200000000000000000:ℚ) (4068380217666,4073889629233), powerIntervalFromScaled (3571478570029681/6250000000000000:ℚ) (4388643566732,4394085623530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6385802824711,6399263389891), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6569370990203,6582342620073)⟩,⟨powerIntervalFromScaled (72647793664412937/200000000000000000:ℚ) (2252869493635,2257927577589), powerIntervalFromScaled (1232618736847653/3125000000000000:ℚ) (2543329794660,2548574904134)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729)⟩,⟨powerIntervalFromScaled (295113048026291117/1000000000000000000:ℚ) (1659521737585,1664012866639), powerIntervalFromScaled (161692448201477073/500000000000000000:ℚ) (1898696086722,1903448816048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972)⟩,⟨powerIntervalFromScaled (537473904601991117/1000000000000000000:ℚ) (4010213269526,4015730928177), powerIntervalFromScaled (282881398353177073/500000000000000000:ℚ) (4324665207593,4330123615356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6569370990203,6582342620073), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6755701489494,6768152265734)⟩,⟨powerIntervalFromScaled (355095447725791117/1000000000000000000:ℚ) (2178932311252,2183934053124), powerIntervalFromScaled (192939754936827073/500000000000000000:ℚ) (2462531383336,2467729741639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332)⟩,⟨powerIntervalFromScaled (144268743836072933/500000000000000000:ℚ) (1605390408606,1609815373221), powerIntervalFromScaled (316312237874097991/1000000000000000000:ℚ) (1837899047380,1842589823910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (265675869178072933/500000000000000000:ℚ) (3943168748506,3948694336925), powerIntervalFromScaled (559252268260397991/1000000000000000000:ℚ) (4251623590378,4257098923382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6755701489494,6768152265734), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6944799042065,6956696632697)⟩,⟨powerIntervalFromScaled (173054960717822933/500000000000000000:ℚ) (2098273930995,2103209894667), powerIntervalFromScaled (376478927891897991/1000000000000000000:ℚ) (2374752475498,2379895514617)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439)⟩,⟨powerIntervalFromScaled (26437652493555097/100000000000000000:ℚ) (1411518312854,1415683044164), powerIntervalFromScaled (316596528657734071/1000000000000000000:ℚ) (1840330574994,1845023886775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (50786555627915097/100000000000000000:ℚ) (3689359745642,3694899562258), powerIntervalFromScaled (560021247924834071/1000000000000000000:ℚ) (4260229988358,4265703424573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6944799042065,6956696632697), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7331313919918,7342006509252)⟩,⟨powerIntervalFromScaled (31688280065425097/100000000000000000:ℚ) (1842780088764,1847475949657), powerIntervalFromScaled (374352577302434071/1000000000000000000:ℚ) (2355039517093,2360169467419)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439), powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811)⟩,⟨powerIntervalFromScaled (53016037196902167/250000000000000000:ℚ) (1020382796751,1023893289384), powerIntervalFromScaled (309980758313991743/1000000000000000000:ℚ) (1784014135876,1788647473522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285)⟩,⟨powerIntervalFromScaled (113992026985052167/250000000000000000:ℚ) (3148143348882,3153623218983), powerIntervalFromScaled (554141465951391743/1000000000000000000:ℚ) (4194565623503,4200052866260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7331313919918,7342006509252), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8137750212856,8145627060458)⟩,⟨powerIntervalFromScaled (63362038780727167/250000000000000000:ℚ) (1326492392658,1330530633816), powerIntervalFromScaled (362666557827991743/1000000000000000000:ℚ) (2247646633031,2252700858400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216)⟩,⟨powerIntervalFromScaled (33396140193046319/200000000000000000:ℚ) (717793350351,720644159655), powerIntervalFromScaled (258924613645674469/1000000000000000000:ℚ) (1368889231594,1372991540021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (82008275611406319/200000000000000000:ℚ) (2692769835438,2698091316610), powerIntervalFromScaled (503616522803274469/1000000000000000000:ℚ) (3644022821057,3649562463802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8137750212856,8145627060458), powerIntervalFromScaled (814772927/856582400:ℚ) (8988964265727,8993463564510)⟩,⟨powerIntervalFromScaled (39182646907166319/200000000000000000:ℚ) (908095645704,911379698027), powerIntervalFromScaled (300468515844574469/1000000000000000000:ℚ) (1704031944975,1708575481530)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (99868463559612769/500000000000000000:ℚ) (934299022292,937637700027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8988964265727,8993463564510), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (114396786713762769/500000000000000000:ℚ) (1141023740476,1144756771448)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3026903284833/10000000000000:ℚ) (1722608307917,1727173196064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15022294858872,15051159005509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3774259005509/10000000000000:ℚ) (2383548598629,2388697398476)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060)⟩,⟨powerIntervalFromScaled (159315609719483611/1000000000000000000:ℚ) (669830763193,672561068474), powerIntervalFromScaled (437023009514934071/1000000000000000000:ℚ) (2957541597515,2962968136191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246226186457634071/1000000000000000000:ℚ) (1271240579674,1275192252477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15022294858872,15051159005509), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17395884990596,17441374586586)⟩,⟨powerIntervalFromScaled (233566461565283611/1000000000000000000:ℚ) (1176226330662,1180020577365), powerIntervalFromScaled (557589940167534071/1000000000000000000:ℚ) (4233037938131,4238517277795)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060), powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826)⟩,⟨powerIntervalFromScaled (29672830942699091/100000000000000000:ℚ) (1672906658434,1677413734182), powerIntervalFromScaled (91551690170459081/200000000000000000:ℚ) (3166351955040,3171835993976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436)⟩,⟨powerIntervalFromScaled (10720437216159091/100000000000000000:ℚ) (373908693450,375762296060), powerIntervalFromScaled (55938596202659081/200000000000000000:ℚ) (1533494798579,1537827616990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17395884990596,17441374586586), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18651821264645,18706745252387)⟩,⟨powerIntervalFromScaled (41643610631519091/100000000000000000:ℚ) (2754799937780,2760149411542), powerIntervalFromScaled (120677489341679081/200000000000000000:ℚ) (4754490077409,4759812276761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778)⟩,⟨powerIntervalFromScaled (22918563559760897/62500000000000000:ℚ) (2284504347333,2289585414546), powerIntervalFromScaled (455465131394518553/1000000000000000000:ℚ) (3143033906873,3148512578733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648)⟩,⟨powerIntervalFromScaled (11867265215029647/62500000000000000:ℚ) (867214616183,870411155140), powerIntervalFromScaled (284285020181518553/1000000000000000000:ℚ) (1570691006966,1575072117942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18651821264645,18706745252387), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19297155440207,19357085200883)⟩,⟨powerIntervalFromScaled (31952741766423397/62500000000000000:ℚ) (3725534096949,3731073450473), powerIntervalFromScaled (614165312505018553/1000000000000000000:ℚ) (4880000340265,4885271492627)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102)⟩,⟨powerIntervalFromScaled (200996490929667413/500000000000000000:ℚ) (2615345507311,2620629024551), powerIntervalFromScaled (28191639804158849/62500000000000000:ℚ) (3098461699669,3103929386226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16319153809633,16356897283347)⟩,⟨powerIntervalFromScaled (116018034164967413/500000000000000000:ℚ) (1164901551214,1168676280224), powerIntervalFromScaled (17716202680690099/62500000000000000:ℚ) (1563981035592,1568353533921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19297155440207,19357085200883), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19624173857907,19686679645250)⟩,⟨powerIntervalFromScaled (279745116967417413/500000000000000000:ℚ) (4254286299228,4259761048187), powerIntervalFromScaled (38527342442583849/62500000000000000:ℚ) (4906593625953,4911853334768)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (102800055385551071/250000000000000000:ℚ) (2703977220759,2709303917329), powerIntervalFromScaled (57664558071673469/125000000000000000:ℚ) (3202638322577,3208130200142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16319153809633,16356897283347), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (61200944507451071/250000000000000000:ℚ) (1260447538304,1264381882873), powerIntervalFromScaled (37171217475860969/125000000000000000:ℚ) (1678231445697,1682744820426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19624173857907,19686679645250), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (143826445714301071/250000000000000000:ℚ) (4432445740577,4437875792435), powerIntervalFromScaled (79181155176485969/125000000000000000:ℚ) (5107162308491,5112328806758)⟩⟩])))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845)⟩,⟨powerIntervalFromScaled (21000375229237121/50000000000000000:ℚ) (2789639679749,2795003950551), powerIntervalFromScaled (117792179214342783/250000000000000000:ℚ) (3303804915135,3309315401073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16920860055123,16962892036129)⟩,⟨powerIntervalFromScaled (12862870011027121/50000000000000000:ℚ) (1355937014435,1360019963143), powerIntervalFromScaled (77742389146442783/250000000000000000:ℚ) (1792395532880,1797037963885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20286927161096,20354732685271)⟩,⟨powerIntervalFromScaled (29540513031037121/50000000000000000:ℚ) (4609358588188,4614733592102), powerIntervalFromScaled (162538405374992783/250000000000000000:ℚ) (5306595438935,5311657504212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845), powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888)⟩,⟨powerIntervalFromScaled (428412771062601103/1000000000000000000:ℚ) (2872186268396,2877582998324), powerIntervalFromScaled (96124136118307511/200000000000000000:ℚ) (3401803879291,3407327943291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16920860055123,16962892036129), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808)⟩,⟨powerIntervalFromScaled (269395005249101103/1000000000000000000:ℚ) (1451126789710,1455347780529), powerIntervalFromScaled (64851304416707511/200000000000000000:ℚ) (1906232424076,1910992626790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20286927161096,20354732685271), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20622667512569,20693197303050)⟩,⟨powerIntervalFromScaled (606001715846401103/1000000000000000000:ℚ) (4784837368081,4790147676611), powerIntervalFromScaled (133309684981547511/200000000000000000:ℚ) (5504697458104,5509644624385)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594)⟩,⟨powerIntervalFromScaled (436414018654242909/1000000000000000000:ℚ) (2951478238627,2956902783416), powerIntervalFromScaled (122417527130953889/250000000000000000:ℚ) (3496485277750,3502018422964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598)⟩,⟨powerIntervalFromScaled (281214719841942909/1000000000000000000:ℚ) (1545789443485,1550138373081), powerIntervalFromScaled (84307132431053889/250000000000000000:ℚ) (2019515060958,2024382289955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20622667512569,20693197303050), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20961320610157,21034624633517)⟩,⟨powerIntervalFromScaled (620878253866442909/1000000000000000000:ℚ) (4958701680862,4963938339199), powerIntervalFromScaled (170657880529028889/250000000000000000:ℚ) (5701279703615,5706102250900)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939), powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327)⟩,⟨powerIntervalFromScaled (226869099251923283/500000000000000000:ℚ) (3125511275364,3130985742824), powerIntervalFromScaled (19385270376368697/40000000000000000:ℚ) (3443667759780,3449196321732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17689197299374,17736852747264)⟩,⟨powerIntervalFromScaled (151221811495023283/500000000000000000:ℚ) (1720542442419,1725104971043), powerIntervalFromScaled (13367374232116697/40000000000000000:ℚ) (1992742871044,1997585690663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20961320610157,21034624633517), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21131740279049,21206450241981)⟩,⟨powerIntervalFromScaled (322583466300773283/500000000000000000:ℚ) (5246803367433,5251897945611), powerIntervalFromScaled (27245764210984697/40000000000000000:ℚ) (5683006524612,5687841090979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680)⟩,⟨powerIntervalFromScaled (14297985331137283/31250000000000000:ℚ) (3164082920041,3169566448100), powerIntervalFromScaled (244375113033406621/500000000000000000:ℚ) (3486822841205,3492355238231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17689197299374,17736852747264), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (9632053202256033/31250000000000000:ℚ) (1769168721288,1773785806710), powerIntervalFromScaled (170159472156606621/500000000000000000:ℚ) (2046810772004,2051702337409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21131740279049,21206450241981), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21302889140569,21379017637318)⟩,⟨powerIntervalFromScaled (2548750001717551/3906250000000000:ℚ) (5334563689813,5339610198392), powerIntervalFromScaled (344418127665306621/500000000000000000:ℚ) (5777708388792,5782479714231)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (73/128:ℚ) (3023572987444,3040600256490)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19454337730373,19515502404116)⟩,⟨powerIntervalFromScaled (46123091637877919/100000000000000000:ℚ) (3201764306287,3207256002346), powerIntervalFromScaled (492766697330397619/1000000000000000000:ℚ) (3529074719290,3534610092321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18001582897957,18051570443977)⟩,⟨powerIntervalFromScaled (31392744712777919/100000000000000000:ℚ) (1817542659826,1822212020893), powerIntervalFromScaled (346373501316497619/1000000000000000000:ℚ) (2100626038205,2105563985300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21302889140569,21379017637318), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21474767527742,21552327186539)⟩,⟨powerIntervalFromScaled (65971346373277919/100000000000000000:ℚ) (5421826372194,5426822930718), powerIntervalFromScaled (696449175572697619/1000000000000000000:ℚ) (5871927280705,5876633371232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3023572987444,3040600256490), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19454337730373,19515502404116), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460)⟩,⟨powerIntervalFromScaled (116206030843256509/250000000000000000:ℚ) (3238540608383,3244039632581), powerIntervalFromScaled (124170229031231891/250000000000000000:ℚ) (3570407541761,3575945089396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18001582897957,18051570443977), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088)⟩,⟨powerIntervalFromScaled (79887160032856509/250000000000000000:ℚ) (1865640663408,1870360078780), powerIntervalFromScaled (88086946721931891/250000000000000000:ℚ) (2154164586415,2159146616060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21474767527742,21552327186539), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21647375772477,21726379255447)⟩,⟨powerIntervalFromScaled (166716775777481509/250000000000000000:ℚ) (5508571120824,5513515932231), powerIntervalFromScaled (175995655830906891/250000000000000000:ℚ) (5965642085066,5970281034457)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (75/128:ℚ) (3202751591520,3219917487352)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19728404592732,19791736903898)⟩,⟨powerIntervalFromScaled (58539365258775289/125000000000000000:ℚ) (3274397427517,3279902991396), powerIntervalFromScaled (50049262866577399/100000000000000000:ℚ) (3610805879323,3616344856514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18316858917148,18369226260396)⟩,⟨powerIntervalFromScaled (40636133444462789/125000000000000000:ℚ) (1913439790782,1918207098676), powerIntervalFromScaled (35824156431557399/100000000000000000:ℚ) (2207402957707,2212426835397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21647375772477,21726379255447), powerIntervalFromScaled (99015454071/68526592000:ℚ) (21820714205585,21901174208641)⟩,⟨powerIntervalFromScaled (84242587764562789/125000000000000000:ℚ) (5594778002986,5599669352825), powerIntervalFromScaled (71143635914007399/100000000000000000:ℚ) (6058832045011,6063402034047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3202751591520,3219917487352), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19728404592732,19791736903898), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982)⟩,⟨powerIntervalFromScaled (2948144286591363/6250000000000000:ℚ) (3309320785644,3314832150815), powerIntervalFromScaled (3151259902338007/6250000000000000:ℚ) (3650254719623,3655794436349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18316858917148,18369226260396), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (2065928239351363/6250000000000000:ℚ) (1960917727103,1965730824975), powerIntervalFromScaled (2275341250115507/6250000000000000:ℚ) (2260318292932,2265381848429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (21820714205585,21901174208641), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21994783156777,22076712409527)⟩,⟨powerIntervalFromScaled (531979724328061/781250000000000:ℚ) (5680427438759,5685263694396), powerIntervalFromScaled (70196303391463/97656250000000:ℚ) (6151476754083,6155976049772)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (77/128:ℚ) (3387411903068,3404671393224)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20004497771611,20070032049632)⟩,⟨powerIntervalFromScaled (59373548866240343/125000000000000000:ℚ) (3343297119725,3348813596509), powerIntervalFromScaled (507807535794645117/1000000000000000000:ℚ) (3688739461573,3694279281490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18635028198980,18689823326323)⟩,⟨powerIntervalFromScaled (41990847999752843/125000000000000000:ℚ) (2008052758970,2012909603138), powerIntervalFromScaled (369786663463745117/1000000000000000000:ℚ) (2312888309972,2317989436880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21994783156777,22076712409527), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22169582954678,22252994220328)⟩,⟨powerIntervalFromScaled (85980865916902843/125000000000000000:ℚ) (5765500193143,5770279802962), powerIntervalFromScaled (726103752864245117/1000000000000000000:ℚ) (6243556148582,6247983103383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3387411903068,3404671393224), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20004497771611,20070032049632), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145)⟩,⟨powerIntervalFromScaled (239085308124718597/500000000000000000:ℚ) (3376313276327,3381834222388), powerIntervalFromScaled (127827559629356177/250000000000000000:ℚ) (3726245909996,3731785249088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18635028198980,18689823326323), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855)⟩,⟨powerIntervalFromScaled (170611829493168597/500000000000000000:ℚ) (2054823751302,2059722356527), powerIntervalFromScaled (93859381772106177/250000000000000000:ℚ) (2365091282571,2370227937873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22169582954678,22252994220328), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22345113926834,22430020002085)⟩,⟨powerIntervalFromScaled (347339567278068597/500000000000000000:ℚ) (5849977368595,5854698861181), powerIntervalFromScaled (183329236827856177/250000000000000000:ℚ) (6335050500269,6339403551297)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20282618861674,20350389598192)⟩,⟨powerIntervalFromScaled (240624771723745127/500000000000000000:ℚ) (3408356506547,3413881325515), powerIntervalFromScaled (51470945110213703/100000000000000000:ℚ) (3762760270618,3768298595821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431)⟩,⟨powerIntervalFromScaled (173219470099645127/500000000000000000:ℚ) (2101210125883,2106148564897), powerIntervalFromScaled (38100696622603703/100000000000000000:ℚ) (2416906020666,2422076224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22345113926834,22430020002085), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22521376399718,22607790114676)⟩,⟨powerIntervalFromScaled (350715231643595127/500000000000000000:ℚ) (5933840397890,5938502381213), powerIntervalFromScaled (74044950275053703/100000000000000000:ℚ) (6425940409441,6430218077668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20282618861674,20350389598192), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830)⟩,⟨powerIntervalFromScaled (484224956774850969/1000000000000000000:ℚ) (3439414461277,3444942601356), powerIntervalFromScaled (51800493500503009/100000000000000000:ℚ) (3798269145343,3803805973167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (351572427123150969/1000000000000000000:ℚ) (2147191841404,2152168244406), powerIntervalFromScaled (38649475903263009/100000000000000000:ℚ) (2468311852023,2473513686030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22521376399718,22607790114676), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22698370698736,22786304916814)⟩,⟨powerIntervalFromScaled (708100710579250969/1000000000000000000:ℚ) (6017071037326,6021672197911), powerIntervalFromScaled (74750119470343009/100000000000000000:ℚ) (6516206798269,6520407687716)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830), powerIntervalFromScaled (962806773/685265920:ℚ) (20562769448438,20632811296496)⟩,⟨powerIntervalFromScaled (487096643035401351/1000000000000000000:ℚ) (3469475186763,3475006139325), powerIntervalFromScaled (521196454509042599/1000000000000000000:ℚ) (3832759527836,3838294422968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594)⟩,⟨powerIntervalFromScaled (356623921730201351/1000000000000000000:ℚ) (2192749374909,2197761929013), powerIntervalFromScaled (391900686418842599/1000000000000000000:ℚ) (2519288605126,2524520213540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22698370698736,22786304916814), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22876097148239,22965564766062)⟩,⟨powerIntervalFromScaled (714689675986301351/1000000000000000000:ℚ) (6099651360234,6104190462324), powerIntervalFromScaled (754471801465642599/1000000000000000000:ℚ) (6605830904498,6609953701412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20562769448438,20632811296496), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020)⟩,⟨powerIntervalFromScaled (15308262235179809/31250000000000000:ℚ) (3498527120458,3504060418632), powerIntervalFromScaled (262141888327931903/500000000000000000:ℚ) (3866218799376,3871751373276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278)⟩,⟨powerIntervalFromScaled (11299788388073559/31250000000000000:ℚ) (2237863704483,2242910653138), powerIntervalFromScaled (198612265990831903/500000000000000000:ℚ) (2569816593169,2575076181102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22876097148239,22965564766062), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23054556071526,23145570018836)⟩,⟨powerIntervalFromScaled (11268705648528967/15625000000000000:ℚ) (6181563750794,6186039635504), powerIntervalFromScaled (380680552018731903/500000000000000000:ℚ) (6694794275374,6698837747406)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20844951108390,20917298881622)⟩,⟨powerIntervalFromScaled (98505598795279779/200000000000000000:ℚ) (3526559087154,3532094304400), powerIntervalFromScaled (131816667795226023/250000000000000000:ℚ) (3898634724979,3904164634463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217)⟩,⟨powerIntervalFromScaled (73296030790699779/200000000000000000:ℚ) (2282516293109,2287595935488), powerIntervalFromScaled (100616520485101023/250000000000000000:ℚ) (2619876599094,2625162432176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23054556071526,23145570018836), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23233747790853,23326321030416)⟩,⟨powerIntervalFromScaled (145524594304099779/200000000000000000:ℚ) (6262790898114,6267202482584), powerIntervalFromScaled (192042221515076023/250000000000000000:ℚ) (6783078761879,6787041757249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20844951108390,20917298881622), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919)⟩,⟨powerIntervalFromScaled (247543622247834469/500000000000000000:ℚ) (3553560295390,3559097044065), powerIntervalFromScaled (530144910450506023/1000000000000000000:ℚ) (3929995449778,3935522395587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (185642253706834469/500000000000000000:ℚ) (2326689073588,2331799763941), powerIntervalFromScaled (407625125074506023/1000000000000000000:ℚ) (2669449861575,2674760265295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23233747790853,23326321030416), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23413672627442,23507818154954)⟩,⟨powerIntervalFromScaled (366983456370984469/500000000000000000:ℚ) (6343315790593,6347662067125), powerIntervalFromScaled (774894933754006023/1000000000000000000:ℚ) (6870666513207,6874547959863)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21129165409095,21203854080927)⟩,⟨powerIntervalFromScaled (497541939514794793/1000000000000000000:ℚ) (3579520334107,3585058264016), powerIntervalFromScaled (532918269400910783/1000000000000000000:ℚ) (3960289495643,3965813221005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549)⟩,⟨powerIntervalFromScaled (376006100134594793/1000000000000000000:ℚ) (2370364434425,2375504581413), powerIntervalFromScaled (412701452663110783/1000000000000000000:ℚ) (2718518061877,2723851420898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23413672627442,23507818154954), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23594330901484,23690061745480)⟩,⟨powerIntervalFromScaled (740228794156894793/1000000000000000000:ℚ) (6423121710509,6427401745710), powerIntervalFromScaled (781539035856210783/1000000000000000000:ℚ) (6957539971471,6961338876241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21129165409095,21203854080927), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21272035287180,21347907573066)⟩,⟨powerIntervalFromScaled (499891877735767861/1000000000000000000:ℚ) (3604429169556,3609967966501), powerIntervalFromScaled (267793262740059147/500000000000000000:ℚ) (3989505758040,3995026047221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (380644745658267861/1000000000000000000:ℚ) (2413525206631,2418693272627), powerIntervalFromScaled (208847429213709147/500000000000000000:ℚ) (2767063311535,2772418068983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23594330901484,23690061745480), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23775722932148,23873052153910)⟩,⟨powerIntervalFromScaled (746408426974667861/1000000000000000000:ℚ) (6502192228871,6506405162774), powerIntervalFromScaled (394050491782259147/500000000000000000:ℚ) (7043681866653,7047397314392)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21272035287180,21347907573066), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21415413909300,21492478612164)⟩,⟨powerIntervalFromScaled (251068430039945983/500000000000000000:ℚ) (3628277142443,3633816526755), powerIntervalFromScaled (107629891718177559/200000000000000000:ℚ) (4017633503112,4023150179956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999)⟩,⟨powerIntervalFromScaled (192600129841145983/500000000000000000:ℚ) (2456154651341,2461349151714), powerIntervalFromScaled (84521027694877559/200000000000000000:ℚ) (2815068140771,2820442797504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23775722932148,23873052153910), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23957849037591,24056789731052)⟩,⟨powerIntervalFromScaled (376252812288345983/500000000000000000:ℚ) (6580511200467,6584656245663), powerIntervalFromScaled (158916114095937559/200000000000000000:ℚ) (7129075211759,7132706364485)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21415413909300,21492478612164), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458)⟩,⟨powerIntervalFromScaled (12606917240980721/25000000000000000:ℚ) (3651054965304,3656594690369), powerIntervalFromScaled (33787928189780199/62500000000000000:ℚ) (4044662364988,4050175291445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9741811500288221/25000000000000000:ℚ) (2498236448209,2503455950584), powerIntervalFromScaled (26714505702680199/62500000000000000:ℚ) (2862515487617,2867908601475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23957849037591,24056789731052), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24140709534959,24241274826618)⟩,⟨powerIntervalFromScaled (18963005061708221/25000000000000000:ℚ) (6658062759155,6662139199907), powerIntervalFromScaled (50061099534530199/62500000000000000:ℚ) (7213703298192,7217249394223)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21703698159045,21783174183599)⟩,⟨powerIntervalFromScaled (253155585814360111/500000000000000000:ℚ) (3672753720105,3678293570881), powerIntervalFromScaled (271479243733521949/500000000000000000:ℚ) (4070582343283,4076091417931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438)⟩,⟨powerIntervalFromScaled (197030583255360111/500000000000000000:ℚ) (2539754684510,2544997808008), powerIntervalFromScaled (216087758725471949/500000000000000000:ℚ) (2909388687669,2914798872706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24140709534959,24241274826618), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24324304740398,24426507789227)⟩,⟨powerIntervalFromScaled (382225989115310111/500000000000000000:ℚ) (6734831313323,6738838504682), powerIntervalFromScaled (403645924014921949/500000000000000000:ℚ) (7297549691305,7301010044382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21703698159045,21783174183599), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21848604172026,21929299140655)⟩,⟨powerIntervalFromScaled (127060028335075911/250000000000000000:ℚ) (3693364856049,3698904647572), powerIntervalFromScaled (54520415482947717/100000000000000000:ℚ) (4095383800827,4100888957382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (99591550264825911/250000000000000000:ℚ) (2580693844903,2585959259363), powerIntervalFromScaled (43683522004617717/100000000000000000:ℚ) (2955671464464,2961097390159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24324304740398,24426507789227), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24508634969058,24612488966415)⟩,⟨powerIntervalFromScaled (192575192868900911/250000000000000000:ℚ) (6810801541574,6814738908485), powerIntervalFromScaled (81352313740547717/100000000000000000:ℚ) (7380598226156,7383972224571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21848604172026,21929299140655), powerIntervalFromScaled (14907843721/10278988800:ℚ) (21994019699761,22075942494116)⟩,⟨powerIntervalFromScaled (255031662049371569/500000000000000000:ℚ) (3712880187606,3718419763490), powerIntervalFromScaled (547343642317211979/1000000000000000000:ℚ) (4119057461569,4124558667387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499)⟩,⟨powerIntervalFromScaled (201293693753921569/500000000000000000:ℚ) (2621038801811,2626325226993), powerIntervalFromScaled (441411004155511979/1000000000000000000:ℚ) (3001347920386,3006788310843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24508634969058,24612488966415), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24693700535105,24799218704638)⟩,⟨powerIntervalFromScaled (388033201900971569/500000000000000000:ℚ) (6885958388572,6889825424980), powerIntervalFromScaled (819671263369411979/1000000000000000000:ℚ) (7462833003420,7466120109127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (14907843721/10278988800:ℚ) (21994019699761,22075942494116), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895)⟩,⟨powerIntervalFromScaled (255890307608874663/500000000000000000:ℚ) (3731291892728,3736831123651), powerIntervalFromScaled (137344185330677633/250000000000000000:ℚ) (4141594408689,4147091663252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (203362275817274663/500000000000000000:ℚ) (2660774806360,2666081011132), powerIntervalFromScaled (111475669259827633/250000000000000000:ℚ) (3046402528124,3051856161252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24693700535105,24799218704638), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24879501751720,24986697349286)⟩,⟨powerIntervalFromScaled (390874349376074663/500000000000000000:ℚ) (6960287061070,6964083329017), powerIntervalFromScaled (206434007690452633/250000000000000000:ℚ) (7544238385495,7547438133225)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22433325282379,22518985039202)⟩,⟨powerIntervalFromScaled (250126590207748249/500000000000000000:ℚ) (3608263807332,3613802714702), powerIntervalFromScaled (566123225978069129/1000000000000000000:ℚ) (4328720499634,4334177913030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (198819450780648249/500000000000000000:ℚ) (2573762796702,2579024506462), powerIntervalFromScaled (467633204363469129/1000000000000000000:ℚ) (3267385013721,3272889345343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24879501751720,24986697349286), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25253312384516,25363902734103)⟩,⟨powerIntervalFromScaled (387104431113698249/500000000000000000:ℚ) (6861715886067,6865605743585), powerIntervalFromScaled (850614995468169129/1000000000000000000:ℚ) (7881125432802,7883949776007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22433325282379,22518985039202), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (125710331853301279/250000000000000000:ℚ) (3635770933564,3641310453668), powerIntervalFromScaled (569759502170738213/1000000000000000000:ℚ) (4369701337686,4375148382695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (101294102623676279/250000000000000000:ℚ) (2645883023316,2651181920721), powerIntervalFromScaled (476342821031538213/1000000000000000000:ℚ) (3357336862080,3362855299057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25253312384516,25363902734103), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25630069353528,25744107862841)⟩,⟨powerIntervalFromScaled (196210009406726279/250000000000000000:ℚ) (7000831370035,7004588531885), powerIntervalFromScaled (862476031505538213/1000000000000000000:ℚ) (8043388247580,8046023993723)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23026210814693,23116978712685)⟩,⟨powerIntervalFromScaled (505002061896635179/1000000000000000000:ℚ) (3658786690804,3664326482857), powerIntervalFromScaled (286483528133694931/500000000000000000:ℚ) (4405953054867,4411390445856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (412374325146335179/1000000000000000000:ℚ) (2715347393458,2720679309718), powerIntervalFromScaled (242356569011394931/500000000000000000:ℚ) (3444518810790,3450047456206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25630069353528,25744107862841), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26009775129546,26127315460806)⟩,⟨powerIntervalFromScaled (795134323378335179/1000000000000000000:ℚ) (7136388309361,7140012171308), powerIntervalFromScaled (437000365539744931/500000000000000000:ℚ) (8202061481935,8204508044327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23026210814693,23116978712685), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23325719014255,23419095126796)⟩,⟨powerIntervalFromScaled (506733970455806661/1000000000000000000:ℚ) (3677268247745,3682808100395), powerIntervalFromScaled (575744309278423367/1000000000000000000:ℚ) (4437418955686,4442847603242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (419231345198506661/1000000000000000000:ℚ) (2782056151267,2787417257269), powerIntervalFromScaled (492742699952423367/1000000000000000000:ℚ) (3528821791214,3534357148704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26009775129546,26127315460806), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26392432168273,26513528236849)⟩,⟨powerIntervalFromScaled (805090401941106661/1000000000000000000:ℚ) (7268281644482,7271772093012), powerIntervalFromScaled (885187620283723367/1000000000000000000:ℚ) (8357030695017,8359288035801)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23325719014255,23419095126796), powerIntervalFromScaled (755890199/503872000:ℚ) (23627272833256,23723293461045)⟩,⟨powerIntervalFromScaled (10160713334375183/20000000000000000:ℚ) (3691178551106,3696718357138), powerIntervalFromScaled (578089712681413563/1000000000000000000:ℚ) (4464047892365,4469468878214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345)⟩,⟨powerIntervalFromScaled (8514923928937183/20000000000000000:ℚ) (2845914823863,2851301615684), powerIntervalFromScaled (500430080911413563/1000000000000000000:ℚ) (3610141793652,3615680752863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26392432168273,26513528236849), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26778042910516,26902748883578)⟩,⟨powerIntervalFromScaled (16294139642411183/20000000000000000:ℚ) (7396410128311,7399767525689), powerIntervalFromScaled (896035254934713563/1000000000000000000:ℚ) (8508185224194,8510253839646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (755890199/503872000:ℚ) (23627272833256,23723293461045), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956)⟩,⟨powerIntervalFromScaled (127226447580781493/250000000000000000:ℚ) (3700486326098,3706026056868), powerIntervalFromScaled (29000087362253409/50000000000000000:ℚ) (4485794250097,4491208801743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (107979407446531493/250000000000000000:ℚ) (2906834047384,2912243331479), powerIntervalFromScaled (25388694165268409/50000000000000000:ℚ) (3688379705627,3693919527388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26778042910516,26902748883578), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27166609782383,27294980077564)⟩,⟨powerIntervalFromScaled (205995699512281493/250000000000000000:ℚ) (7520676239023,7523901408240), powerIntervalFromScaled (45327110970293409/50000000000000000:ℚ) (8655418098826,8657299004531)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24544222846338,24648396346959)⟩,⟨powerIntervalFromScaled (119695262753833097/250000000000000000:ℚ) (3382658523661,3388180272845), powerIntervalFromScaled (612524312270659363/1000000000000000000:ℚ) (4860823014320,4866102283811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (101795616331083097/250000000000000000:ℚ) (2665184672149,2670493016721), powerIntervalFromScaled (551429836575459363/1000000000000000000:ℚ) (4164392972822,4169886042536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27166609782383,27294980077564), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27952621547020,28088484734639)⟩,⟨powerIntervalFromScaled (200588663324033097/250000000000000000:ℚ) (7231962666448,7235490214286), powerIntervalFromScaled (956533151038659363/1000000000000000000:ℚ) (9366908221137,9367830101536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24544222846338,24648396346959), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732)⟩,⟨powerIntervalFromScaled (477069098602044223/1000000000000000000:ℚ) (3364873068078,3370392520774), powerIntervalFromScaled (122917219864520247/200000000000000000:ℚ) (4884921705418,4890190756434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (416514894989444223/1000000000000000000:ℚ) (2755567022958,2760916829625), powerIntervalFromScaled (112997121777420247/200000000000000000:ℚ) (4315924993660,4321385525083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27952621547020,28088484734639), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28750486584038,28894063307597)⟩,⟨powerIntervalFromScaled (817908968670244223/1000000000000000000:ℚ) (7439231431861,7442543616006), powerIntervalFromScaled (195287064941820247/200000000000000000:ℚ) (9655134607042,9655644505580)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732), powerIntervalFromScaled (4018049759/2569747200:ℚ) (25795550909604,25911112297147)⟩,⟨powerIntervalFromScaled (94720903652099813/200000000000000000:ℚ) (3328971673265,3334486058505), powerIntervalFromScaled (307445926801842781/500000000000000000:ℚ) (4888498690294,4893766209313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502)⟩,⟨powerIntervalFromScaled (84889811947499813/200000000000000000:ℚ) (2833163265780,2838545102476), powerIntervalFromScaled (288573442469592781/500000000000000000:ℚ) (4453337199728,4458761296077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28750486584038,28894063307597), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29560223791707,29711736652043)⟩,⟨powerIntervalFromScaled (166415074904739813/200000000000000000:ℚ) (7629631291742,7632737983672), powerIntervalFromScaled (497477144546642781/500000000000000000:ℚ) (9925830814983,9925942007148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (4018049759/2569747200:ℚ) (25795550909604,25911112297147), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26433553016396,26555032767922)⟩,⟨powerIntervalFromScaled (234188805933363277/500000000000000000:ℚ) (3275042521065,3280548197168), powerIntervalFromScaled (613430555113682257/1000000000000000000:ℚ) (4871410705817,4876685507930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (215488056754363277/500000000000000000:ℚ) (2897513477822,2902919446165), powerIntervalFromScaled (587903570012882257/1000000000000000000:ℚ) (4576023212988,4581409382601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29560223791707,29711736652043), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30381851850230,30541525385645)⟩,⟨powerIntervalFromScaled (422422450038513277/500000000000000000:ℚ) (7802572803293,7805486650208), powerIntervalFromScaled (1012079816885982257/1000000000000000000:ℚ) (10178013210551,10178283857843)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26433553016396,26555032767922), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (193987650819687231/500000000000000000:ℚ) (2482239827428,2487449952478), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (181341908773737231/500000000000000000:ℚ) (2247804059539,2252858401481), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30381851850230,30541525385645), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (391402592511387231/500000000000000000:ℚ) (6974134866263,6977917817442), powerIntervalFromScaled (1113210077968743939/1000000000000000000:ℚ) (11706965170135,11709745964307)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T9Pack4Fast.wy smallRowParametersB2T9Pack4Fast.wz smallRowParametersB2T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6767260273129/8000000000000:ℚ),(6495564273129/8000000000000:ℚ),(-4084/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220042459864017783/250000000000000000:ℚ) (8287405649389,8289748543387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (51477517/151161600:ℚ) (1008173123276,1019091910900)⟩,⟨powerIntervalFromScaled (191589801494126071/250000000000000000:ℚ) (6759574359325,6763558950050), powerIntervalFromScaled (862245703502718553/1000000000000000000:ℚ) (8040227206670,8042866674186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1350492975510,1363246920195)⟩,⟨powerIntervalFromScaled (182985926261751071/250000000000000000:ℚ) (6317599017336,6321966318872), powerIntervalFromScaled (828752584082318553/1000000000000000000:ℚ) (7584833866565,7587989556066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (169965762578651071/250000000000000000:ℚ) (5667283615621,5672128452935), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (1008173123276,1019091910900), powerIntervalFromScaled (837540147/2141456000:ℚ) (1353915309109,1366685334562)⟩,⟨powerIntervalFromScaled (79555907379939091/100000000000000000:ℚ) (7141999373465,7145617633834), powerIntervalFromScaled (177455121828419081/200000000000000000:ℚ) (8386057886405,8388279301519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1350492975510,1363246920195), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (76178412236819091/100000000000000000:ℚ) (6700269240671,6704307772610), powerIntervalFromScaled (170608724783739081/200000000000000000:ℚ) (7914263503318,7917049735031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (69666893188939091/100000000000000000:ℚ) (5874654271407,5879358439803), powerIntervalFromScaled (160233027978759081/200000000000000000:ℚ) (7216189243305,7219732818149)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1353915309109,1366685334562), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1547150100981,1560764800519)⟩,⟨powerIntervalFromScaled (830640495626183611/1000000000000000000:ℚ) (7610276070452,7613403980966), powerIntervalFromScaled (876317510250707863/1000000000000000000:ℚ) (8234078869985,8236486696230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1875378753464,1890173713762)⟩,⟨powerIntervalFromScaled (797699604301883611/1000000000000000000:ℚ) (7170297840055,7173887748918), powerIntervalFromScaled (842682157502607863/1000000000000000000:ℚ) (7773194818635,7776141834377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (725488559396883611/1000000000000000000:ℚ) (6235772611757,6240205761011), powerIntervalFromScaled (777751360803307863/1000000000000000000:ℚ) (6907972203508,6911818405653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1547150100981,1560764800519), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1754111350197,1768504568913)⟩,⟨powerIntervalFromScaled (833613456308933143/1000000000000000000:ℚ) (7650396116863,7653479962841), powerIntervalFromScaled (1372348856506639/1562500000000000:ℚ) (8261553415546,8263927852591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1875378753464,1890173713762), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786)⟩,⟨powerIntervalFromScaled (801854982121633143/1000000000000000000:ℚ) (7225335482431,7228869770302), powerIntervalFromScaled (5284252518224681/6250000000000000:ℚ) (7811212014697,7814116075961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (722159297116433143/1000000000000000000:ℚ) (6193704233636,6198170609312), powerIntervalFromScaled (4833991907533431/6250000000000000:ℚ) (6851672719063,6855571993201)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1754111350197,1768504568913), powerIntervalFromScaled (159992501/342632960:ℚ) (1974904693804,1990001652826)⟩,⟨powerIntervalFromScaled (832910509016591117/1000000000000000000:ℚ) (7640903754531,7643998054756), powerIntervalFromScaled (876637941821597991/1000000000000000000:ℚ) (8238510311422,8240912761542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2276366493236,2292238627578)⟩,⟨powerIntervalFromScaled (802686811541391117/1000000000000000000:ℚ) (7236369188708,7239892249935), powerIntervalFromScaled (844976683137897991/1000000000000000000:ℚ) (7804364048919,7807275868067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (715115523641291117/1000000000000000000:ℚ) (6105000962796,6109535986476), powerIntervalFromScaled (765430901978497991/1000000000000000000:ℚ) (6747527556332,6751523167811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1974904693804,1990001652826), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2209630628095,2225348291323)⟩,⟨powerIntervalFromScaled (82854862244715097/100000000000000000:ℚ) (7582086837938,7585245519108), powerIntervalFromScaled (871342012128534071/1000000000000000000:ℚ) (8165367864996,8167858590017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2276366493236,2292238627578), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (80021581010535097/100000000000000000:ℚ) (7203608673883,7207164994402), powerIntervalFromScaled (841195832185334071/1000000000000000000:ℚ) (7753025668164,7755995359041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (70437586485675097/100000000000000000:ℚ) (5970546989775,5975182363825), powerIntervalFromScaled (753750399372734071/1000000000000000000:ℚ) (6596537333843,6600668313944)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2209630628095,2225348291323), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2458385018221,2474632425108)⟩,⟨powerIntervalFromScaled (205136904664477167/250000000000000000:ℚ) (7474578528478,7477853111852), powerIntervalFromScaled (431219823868134799/500000000000000000:ℚ) (8042888887181,8045525221326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528)⟩,⟨powerIntervalFromScaled (198616331153977167/250000000000000000:ℚ) (7127553527742,7131186196091), powerIntervalFromScaled (417083049411384799/500000000000000000:ℚ) (7657861465966,7660937077677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (172490413626177167/250000000000000000:ℚ) (5791605745657,5796367593259), powerIntervalFromScaled (369211576496884799/500000000000000000:ℚ) (6400076518838,6404375836162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2458385018221,2474632425108), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2721259534124,2737938103197)⟩,⟨powerIntervalFromScaled (808930669688882431/1000000000000000000:ℚ) (7319362155388,7322799964570), powerIntervalFromScaled (849959447997691743/1000000000000000000:ℚ) (7872188281148,7875022866987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (785461852578282431/1000000000000000000:ℚ) (7008995868155,7012745112358), powerIntervalFromScaled (823919921214991743/1000000000000000000:ℚ) (7519831659921,7523057738307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2721259534124,2737938103197), powerIntervalFromScaled (762384863/1284873600:ℚ) (3289716853247,3306932886843)⟩,⟨powerIntervalFromScaled (152913260460506319/200000000000000000:ℚ) (6736313654759,6740319495970), powerIntervalFromScaled (842117583717774469/1000000000000000000:ℚ) (7765531682195,7768487322482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3289716853247,3306932886843), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (399359157337762769/500000000000000000:ℚ) (7183778092908,7187354437176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (1670137434999/5000000000000:ℚ) (1991366383209,1996207933243), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (3867824915303/10000000000000:ℚ) (2471016684084,2476220137462), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (148578443543198929/250000000000000000:ℚ) (4649641545329,4655002572789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (95595301161965929/1000000000000000000:ℚ) (315871460203,317517932004), powerIntervalFromScaled (161812846601473929/250000000000000000:ℚ) (5271770249765,5276851375745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90788076042648929/250000000000000000:ℚ) (2252078491997,2257135992740)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (453519761/377904000:ℚ) (14720929056753,14747804334937)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (322548121592649031/1000000000000000000:ℚ) (1891470089096,1896215610470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (22893415034732217/250000000000000000:ℚ) (296510250143,298084172776), powerIntervalFromScaled (453530481914749031/1000000000000000000:ℚ) (3123405758393,3128879710718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (101353030022717783/250000000000000000:ℚ) (2648148617185,2653448634433)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14720929056753,14747804334937), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16066854336841,16102830751995)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4129294890386779/25000000000000000:ℚ) (706378911334,709201493230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (140044036045557401/1000000000000000000:ℚ) (554063128556,556480416666), powerIntervalFromScaled (8627051476824279/25000000000000000:ℚ) (2089109671440,2094037869399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (3714388111953221/25000000000000000:ℚ) (604444405924,607002000972), powerIntervalFromScaled (398542570596342599/1000000000000000000:ℚ) (2582375518293,2587641827393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16066854336841,16102830751995), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33451441785148721/250000000000000000:ℚ) (518125132364,520438144415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (60197328729078051/500000000000000000:ℚ) (443538551311,445622807529), powerIntervalFromScaled (85168290943473721/250000000000000000:ℚ) (2049946867641,2054841193886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (48526197553076279/250000000000000000:ℚ) (895786054756,899044053994), powerIntervalFromScaled (230785487482071949/500000000000000000:ℚ) (3205239019193,3210731434716)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18202744050806,18254247019502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43346943474544931/500000000000000000:ℚ) (273551841450,275037248786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987)⟩,⟨powerIntervalFromScaled (82780986401205069/500000000000000000:ℚ) (708836019266,711664700831), powerIntervalFromScaled (283874436584593339/1000000000000000000:ℚ) (1567353600423,1571730433049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (293765673079906661/1000000000000000000:ℚ) (1648383064491,1652860799077), powerIntervalFromScaled (219381320727544931/500000000000000000:ℚ) (2974884026176,2980316164608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18202744050806,18254247019502), powerIntervalFromScaled (3473725537/2569747200:ℚ) (18946055782949,19003249162083)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106085282785213563/1000000000000000000:ℚ) (368178569118,370012363939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (161700802607686437/1000000000000000000:ℚ) (684641470205,687409523042), powerIntervalFromScaled (70998881673168507/250000000000000000:ℚ) (1568337638235,1572715733450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (78932805188506493/250000000000000000:ℚ) (1832932837447,1837618420857), powerIntervalFromScaled (465430483449413563/1000000000000000000:ℚ) (3244759938159,3250260139304)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (18946055782949,19003249162083), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19705101612375,19768248908969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (124509568471659363/1000000000000000000:ℚ) (466027518206,468182607710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104)⟩,⟨powerIntervalFromScaled (159238445114840637/1000000000000000000:ℚ) (669353350447,672082430801), powerIntervalFromScaled (71379956540291903/250000000000000000:ℚ) (1580741759310,1585135690285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (84182960968208097/250000000000000000:ℚ) (2015139110634,2020002386619), powerIntervalFromScaled (491148216089859363/1000000000000000000:ℚ) (3512029242262,3517563506820)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19705101612375,19768248908969), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20090535781170,20156759965417)⟩,⟨powerIntervalFromScaled (3125171034779759/125000000000000000:ℚ) (43881989984,44241933182), powerIntervalFromScaled (20540998098220247/200000000000000000:ℚ) (351043668344,352817419607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700)⟩,⟨powerIntervalFromScaled (37837254036119753/200000000000000000:ℚ) (862580847507,865767286153), powerIntervalFromScaled (32076515526045241/125000000000000000:ℚ) (1350934610180,1355010031965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (48575458614792259/125000000000000000:ℚ) (2488158683359,2493372296119), powerIntervalFromScaled (94599330979320247/200000000000000000:ℚ) (3322685484027,3328198922207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20090535781170,20156759965417), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20479916564507,20549284843391)⟩,⟨powerIntervalFromScaled (31700392085244223/1000000000000000000:ℚ) (62232844191,62710333410), powerIntervalFromScaled (4426326249787037/40000000000000000:ℚ) (391770938988,393685445568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (7579389906672963/40000000000000000:ℚ) (864584406028,867775216462), powerIntervalFromScaled (257969579102355777/1000000000000000000:ℚ) (1361464947686,1365556181716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (398893258133544223/1000000000000000000:ℚ) (2585720346746,2590988430375), powerIntervalFromScaled (19384279613107037/40000000000000000:ℚ) (3443408740093,3448937276579)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20479916564507,20549284843391), powerIntervalFromScaled (57037467/40309760:ℚ) (20873248252997,20945828270423)⟩,⟨powerIntervalFromScaled (1192211335612253/31250000000000000:ℚ) (81733664882,82327001513), powerIntervalFromScaled (59181725465642781/500000000000000000:ℚ) (432569722632,434618811136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915)⟩,⟨powerIntervalFromScaled (95069823109757219/500000000000000000:ℚ) (868985691692,872186081220), powerIntervalFromScaled (8115064271306497/31250000000000000:ℚ) (1374786665193,1378897727236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6389655655507689/15625000000000000:ℚ) (2682112374489,2687428831038), powerIntervalFromScaled (247986788121892781/500000000000000000:ℚ) (3562926858552,3568464066224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (20873248252997,20945828270423), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21270535103352,21346394937114)⟩,⟨powerIntervalFromScaled (8870308283919813/200000000000000000:ℚ) (102013609319,102719901727), powerIntervalFromScaled (25163963966712539/200000000000000000:ℚ) (473262821597,475440347862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (38230434602427461/200000000000000000:ℚ) (875804520633,879019684548), powerIntervalFromScaled (52350127036240187/200000000000000000:ℚ) (1390933898700,1395068733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (83747362559199813/200000000000000000:ℚ) (2777227734354,2782586809125), powerIntervalFromScaled (101419065418672539/200000000000000000:ℚ) (3681128121396,3686667969035)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21270535103352,21346394937114), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21671781338952,21750989497748)⟩,⟨powerIntervalFromScaled (50301806873492689/1000000000000000000:ℚ) (122778694880,123594292087), powerIntervalFromScaled (133026228096282257/1000000000000000000:ℚ) (513688855194,515988739400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864)⟩,⟨powerIntervalFromScaled (192523513992117743/1000000000000000000:ℚ) (885066960714,888302065479), powerIntervalFromScaled (264176373991707311/1000000000000000000:ℚ) (1409945915006,1414108378639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (428288861119892689/1000000000000000000:ℚ) (2870963778004,2876360053532), powerIntervalFromScaled (517971177679482257/1000000000000000000:ℚ) (3797904868195,3803441713924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21671781338952,21750989497748), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22076991150393,22159616570894)⟩,⟨powerIntervalFromScaled (28000327400763277/500000000000000000:ℚ) (143786514011,144707265752), powerIntervalFromScaled (139981660022213283/1000000000000000000:ℚ) (553699979081,556116231483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (194254834611486717/1000000000000000000:ℚ) (896805316504,900065482633), powerIntervalFromScaled (133480157151486723/500000000000000000:ℚ) (1431867058605,1436060899364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (218796587392763277/500000000000000000:ℚ) (2963222006868,2968650396525), powerIntervalFromScaled (528600082442613283/1000000000000000000:ℚ) (3913153297467,3918681881907)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22076991150393,22159616570894), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22486168696031,22572280739989)⟩,⟨powerIntervalFromScaled (61447197268673587/1000000000000000000:ℚ) (164831721702,165853145196), powerIntervalFromScaled (146685118402043939/1000000000000000000:ℚ) (593160101861,595686841488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (371798021/274106368:ℚ) (19083694306472,19141956750760)⟩,⟨powerIntervalFromScaled (196347280520856061/1000000000000000000:ℚ) (911058082383,914348366971), powerIntervalFromScaled (270103479712826413/1000000000000000000:ℚ) (1456746681056,1460975521299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (446648838461973587/1000000000000000000:ℚ) (3053907862544,3059363603819), powerIntervalFromScaled (538981014779543939/1000000000000000000:ℚ) (4026773287354,4032288726530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22486168696031,22572280739989), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22899318102505,22988986553906)⟩,⟨powerIntervalFromScaled (2082517567133411/31250000000000000:ℚ) (185736985794,186854377744), powerIntervalFromScaled (153135623879343707/1000000000000000000:ℚ) (631943467051,634574935050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19083694306472,19141956750760), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (198801978228256293/1000000000000000000:ℚ) (927869865493,931195244355), powerIntervalFromScaled (66798553908113/244140625000000:ℚ) (1484639054261,1488906371384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (14232967283070911/31250000000000000:ℚ) (3142930538622,3148409186111), powerIntervalFromScaled (549112966397243707/1000000000000000000:ℚ) (4138668233304,4144166011339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22899318102505,22988986553906), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23316443465251,23409738527512)⟩,⟨powerIntervalFromScaled (35789946295985967/500000000000000000:ℚ) (206346989843,207555504091), powerIntervalFromScaled (79666107173275983/500000000000000000:ℚ) (669933509281,672664078117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777)⟩,⟨powerIntervalFromScaled (100810017863474017/500000000000000000:ℚ) (947291280728,950656630133), powerIntervalFromScaled (138735747856514033/500000000000000000:ℚ) (1515603269143,1519912376427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (232005317591785967/500000000000000000:ℚ) (3230202811291,3235700229433), powerIntervalFromScaled (279497473348775983/500000000000000000:ℚ) (4248744900822,4254220862422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23316443465251,23409738527512), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (38132173262437231/500000000000000000:ℚ) (226524269663,227818972211), powerIntervalFromScaled (41318486092607281/250000000000000000:ℚ) (707021920228,709846099610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (140849155310762769/500000000000000000:ℚ) (1549703121418,1554057148616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (236157508315987231/500000000000000000:ℚ) (3315640886469,3321153242059), powerIntervalFromScaled (142156495548207281/250000000000000000:ℚ) (4356913291593,4362363634368)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215041898427942783/250000000000000000:ℚ) (8011725066859,8014398004413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2335001601088,2351001848367)⟩,⟨powerIntervalFromScaled (158292053057451071/250000000000000000:ℚ) (5103828101603,5108996247529), powerIntervalFromScaled (741004817617718553/1000000000000000000:ℚ) (6433034162772,6437305865871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1350492975510,1363246920195)⟩,⟨powerIntervalFromScaled (182985926261751071/250000000000000000:ℚ) (6317599017336,6321966318872), powerIntervalFromScaled (828752584082318553/1000000000000000000:ℚ) (7584833866565,7587989556066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (169965762578651071/250000000000000000:ℚ) (5667283615621,5672128452935), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2335001601088,2351001848367), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2783173928259,2799936224021)⟩,⟨powerIntervalFromScaled (65223398485349091/100000000000000000:ℚ) (5331603807584,5336651972983), powerIntervalFromScaled (150918552272179081/200000000000000000:ℚ) (6607389598973,6611511021497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1350492975510,1363246920195), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (76178412236819091/100000000000000000:ℚ) (6700269240671,6704307772610), powerIntervalFromScaled (170608724783739081/200000000000000000:ℚ) (7914263503318,7917049735031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (69666893188939091/100000000000000000:ℚ) (5874654271407,5879358439803), powerIntervalFromScaled (160233027978759081/200000000000000000:ℚ) (7216189243305,7219732818149)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2783173928259,2799936224021), powerIntervalFromScaled (894817157/1511616000:ℚ) (3273284181608,3290491577637)⟩,⟨powerIntervalFromScaled (657667817914383611/1000000000000000000:ℚ) (5397102212829,5402113139646), powerIntervalFromScaled (2358440266988903/3125000000000000:ℚ) (6608782990281,6612903183705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786)⟩,⟨powerIntervalFromScaled (778108044599483611/1000000000000000000:ℚ) (6912635133370,6916476908890), powerIntervalFromScaled (5399946216270931/6250000000000000:ℚ) (8064195144222,8066806348643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (698412359594283611/1000000000000000000:ℚ) (5896303114129,5900991955781), powerIntervalFromScaled (2497064368450153/3125000000000000:ℚ) (7188309233184,7191881009419)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3273284181608,3290491577637), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3534197578220,3551497598169)⟩,⟨powerIntervalFromScaled (676760914482291117/1000000000000000000:ℚ) (5629267734842,5634137134529), powerIntervalFromScaled (724720658680497991/1000000000000000000:ℚ) (6226061363462,6230502220838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2276366493236,2292238627578)⟩,⟨powerIntervalFromScaled (802686811541391117/1000000000000000000:ℚ) (7236369188708,7239892249935), powerIntervalFromScaled (844976683137897991/1000000000000000000:ℚ) (7804364048919,7807275868067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (715115523641291117/1000000000000000000:ℚ) (6105000962796,6109535986476), powerIntervalFromScaled (765430901978497991/1000000000000000000:ℚ) (6747527556332,6751523167811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3534197578220,3551497598169), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3805749947285,3823050317929)⟩,⟨powerIntervalFromScaled (66877841978655097/100000000000000000:ℚ) (5531822267305,5536752857907), powerIntervalFromScaled (715412723686934071/1000000000000000000:ℚ) (6108735353037,6113267525528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2276366493236,2292238627578), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (80021581010535097/100000000000000000:ℚ) (7203608673883,7207164994402), powerIntervalFromScaled (841195832185334071/1000000000000000000:ℚ) (7753025668164,7755995359041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (70437586485675097/100000000000000000:ℚ) (5970546989775,5975182363825), powerIntervalFromScaled (753750399372734071/1000000000000000000:ℚ) (6596537333843,6600668313944)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3805749947285,3823050317929), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4087989473603,4105193821851)⟩,⟨powerIntervalFromScaled (164372869745902167/250000000000000000:ℚ) (5394972634971,5399984791423), powerIntervalFromScaled (351413857908634799/500000000000000000:ℚ) (5951244386595,5955893795887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528)⟩,⟨powerIntervalFromScaled (198616331153977167/250000000000000000:ℚ) (7127553527742,7131186196091), powerIntervalFromScaled (417083049411384799/500000000000000000:ℚ) (7657861465966,7660937077677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (172490413626177167/250000000000000000:ℚ) (5791605745657,5796367593259), powerIntervalFromScaled (369211576496884799/500000000000000000:ℚ) (6400076518838,6404375836162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4087989473603,4105193821851), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4380962930246,4397970888627)⟩,⟨powerIntervalFromScaled (642927391145882431/1000000000000000000:ℚ) (5220021268476,5225130078235), powerIntervalFromScaled (686999002459491743/1000000000000000000:ℚ) (5755043484970,5759830159719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (785461852578282431/1000000000000000000:ℚ) (7008995868155,7012745112358), powerIntervalFromScaled (823919921214991743/1000000000000000000:ℚ) (7519831659921,7523057738307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4380962930246,4397970888627), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4999292176516,5015590767130)⟩,⟨powerIntervalFromScaled (118740102854766319/200000000000000000:ℚ) (4642582251609,4647945766408), powerIntervalFromScaled (676147244105574469/1000000000000000000:ℚ) (5621757083103,5626631289894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4999292176516,5015590767130), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (313880391174312769/500000000000000000:ℚ) (5039808996684,5045008140945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9633103894711,9634794567043)⟩,⟨powerIntervalFromScaled (1642105432957/10000000000000:ℚ) (700337187844,703144716492), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (3867824915303/10000000000000:ℚ) (2471016684084,2476220137462), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9633103894711,9634794567043), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11528927303276,11536667017654)⟩,⟨powerIntervalFromScaled (32880816725665929/1000000000000000000:ℚ) (65673054693,66171581584), powerIntervalFromScaled (305352634850816389/1000000000000000000:ℚ) (1744952432211,1749542603076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492)⟩,⟨powerIntervalFromScaled (279737126341865929/1000000000000000000:ℚ) (1533851020296,1538184307591), powerIntervalFromScaled (528802807794316389/1000000000000000000:ℚ) (3915362144845,3920890520582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (244703725559016389/1000000000000000000:ℚ) (1259689464757,1263622587017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11528927303276,11536667017654), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58554718151473929/250000000000000000:ℚ) (1181064781399,1184867316728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (35266972240240919/200000000000000000:ℚ) (777745168676,780739837749), powerIntervalFromScaled (120179884598598929/250000000000000000:ℚ) (3402833690398,3408357874306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48549749808399081/200000000000000000:ℚ) (1244906451987,1248815600334)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15859998669954,15894540333116)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51033596571117783/250000000000000000:ℚ) (964728093614,968128817236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (22893415034732217/250000000000000000:ℚ) (296510250143,298084172776), powerIntervalFromScaled (453530481914749031/1000000000000000000:ℚ) (3123405758393,3128879710718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (101353030022717783/250000000000000000:ℚ) (2648148617185,2653448634433)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15859998669954,15894540333116), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17057059568296,17100076517171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167922976576542599/1000000000000000000:ℚ) (723762423222,726627884472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (140044036045557401/1000000000000000000:ℚ) (554063128556,556480416666), powerIntervalFromScaled (8627051476824279/25000000000000000:ℚ) (2089109671440,2094037869399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (3714388111953221/25000000000000000:ℚ) (604444405924,607002000972), powerIntervalFromScaled (398542570596342599/1000000000000000000:ℚ) (2582375518293,2587641827393)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17057059568296,17100076517171), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17672867926859,17720402185702)⟩,⟨powerIntervalFromScaled (9042301035624663/500000000000000000:ℚ) (27244878798,27488063680), powerIntervalFromScaled (68340643838671949/500000000000000000:ℚ) (534594709766,536955961003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175)⟩,⟨powerIntervalFromScaled (88718242487678051/500000000000000000:ℚ) (784906436307,787917812465), powerIntervalFromScaled (143901658853775337/500000000000000000:ℚ) (1599382366799,1603799819938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967)⟩,⟨powerIntervalFromScaled (123487318139324663/500000000000000000:ℚ) (1276931545812,1280892299780), powerIntervalFromScaled (191308413301921949/500000000000000000:ℚ) (2431950114786,2437129743954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17672867926859,17720402185702), powerIntervalFromScaled (100510561/75580800:ℚ) (18300225892391,18352467036258)⟩,⟨powerIntervalFromScaled (6698897965301279/250000000000000000:ℚ) (48594129225,48985204893), powerIntervalFromScaled (149471425683669129/1000000000000000000:ℚ) (609816016084,612388187044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (170811004507430871/1000000000000000000:ℚ) (742155686917,745065832749), powerIntervalFromScaled (71286752973248721/250000000000000000:ℚ) (1577705057707,1582095125469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (67710953711276279/250000000000000000:ℚ) (1462626737193,1466863755266), powerIntervalFromScaled (411154627914869129/1000000000000000000:ℚ) (2703535994644,2708862487212)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18300225892391,18352467036258), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18939156293023,18996296207296)⟩,⟨powerIntervalFromScaled (34135478225606661/1000000000000000000:ℚ) (69394016540,69914991119), powerIntervalFromScaled (80449402864244931/500000000000000000:ℚ) (679649940301,682405325917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987)⟩,⟨powerIntervalFromScaled (82780986401205069/500000000000000000:ℚ) (708836019266,711664700831), powerIntervalFromScaled (283874436584593339/1000000000000000000:ℚ) (1567353600423,1571730433049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (293765673079906661/1000000000000000000:ℚ) (1648383064491,1652860799077), powerIntervalFromScaled (219381320727544931/500000000000000000:ℚ) (2974884026176,2980316164608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18939156293023,18996296207296), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19589681631340,19651914482828)⟩,⟨powerIntervalFromScaled (10023534074956493/250000000000000000:ℚ) (87933982149,88562584387), powerIntervalFromScaled (170951814859713563/1000000000000000000:ℚ) (743056255741,745968571617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (161700802607686437/1000000000000000000:ℚ) (684641470205,687409523042), powerIntervalFromScaled (70998881673168507/250000000000000000:ℚ) (1568337638235,1572715733450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (78932805188506493/250000000000000000:ℚ) (1832932837447,1837618420857), powerIntervalFromScaled (465430483449413563/1000000000000000000:ℚ) (3244759938159,3250260139304)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19589681631340,19651914482828), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19919299347584,19984152185476)⟩,⟨powerIntervalFromScaled (3761189656037833/50000000000000000:ℚ) (221990357286,223265938591), powerIntervalFromScaled (146099896122359363/1000000000000000000:ℚ) (589680605969,592197766324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16586977306956,16626616835008)⟩,⟨powerIntervalFromScaled (189653638924440637/1000000000000000000:ℚ) (865718764490,868912047002), powerIntervalFromScaled (12747893561612167/50000000000000000:ℚ) (1338137371906,1342193410884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718)⟩,⟨powerIntervalFromScaled (18364689940087833/50000000000000000:ℚ) (2289978104981,2295063081770), powerIntervalFromScaled (449049184046559363/1000000000000000000:ℚ) (3078092067773,3083554413545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19919299347584,19984152185476), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20251824094145,20319346302992)⟩,⟨powerIntervalFromScaled (19405902454058097/250000000000000000:ℚ) (232490933795,233810591498), powerIntervalFromScaled (149614768396593063/1000000000000000000:ℚ) (610676877421,613251377681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16586977306956,16626616835008), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104)⟩,⟨powerIntervalFromScaled (189242984592206937/1000000000000000000:ℚ) (862961433730,866148703359), powerIntervalFromScaled (63902148561641903/250000000000000000:ℚ) (1343166681886,1347230360202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (94517545145833097/250000000000000000:ℚ) (2389539062826,2394691757939), powerIntervalFromScaled (461143676612493063/1000000000000000000:ℚ) (3200873086541,3206364597153)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20251824094145,20319346302992), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20587258596562,20657499838320)⟩,⟨powerIntervalFromScaled (9959202056904759/125000000000000000:ℚ) (241583165561,242940407859), powerIntervalFromScaled (30555795556280247/200000000000000000:ℚ) (629778658511,632404377528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700)⟩,⟨powerIntervalFromScaled (37837254036119753/200000000000000000:ℚ) (862580847507,865767286153), powerIntervalFromScaled (32076515526045241/125000000000000000:ℚ) (1350934610180,1355010031965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (48575458614792259/125000000000000000:ℚ) (2488158683359,2493372296119), powerIntervalFromScaled (94599330979320247/200000000000000000:ℚ) (3322685484027,3328198922207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20587258596562,20657499838320), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20925605561778,20998615774147)⟩,⟨powerIntervalFromScaled (81372673624444223/1000000000000000000:ℚ) (249203071135,250591412751), powerIntervalFromScaled (6223649972811037/40000000000000000:ℚ) (646913324294,649584242902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (7579389906672963/40000000000000000:ℚ) (864584406028,867775216462), powerIntervalFromScaled (257969579102355777/1000000000000000000:ℚ) (1361464947686,1365556181716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (398893258133544223/1000000000000000000:ℚ) (2585720346746,2590988430375), powerIntervalFromScaled (19384279613107037/40000000000000000:ℚ) (3443408740093,3448937276579)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20925605561778,20998615774147), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21266867678410,21342697073198)⟩,⟨powerIntervalFromScaled (80780920377629/976562500000000:ℚ) (255297666346,256710628062), powerIntervalFromScaled (79025165604392781/500000000000000000:ℚ) (662016352366,664726542901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915)⟩,⟨powerIntervalFromScaled (95069823109757219/500000000000000000:ℚ) (868985691692,872186081220), powerIntervalFromScaled (8115064271306497/31250000000000000:ℚ) (1374786665193,1378897727236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6389655655507689/15625000000000000:ℚ) (2682112374489,2687428831038), powerIntervalFromScaled (247986788121892781/500000000000000000:ℚ) (3562926858552,3568464066224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21266867678410,21342697073198), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21611047617016,21689746678519)⟩,⟨powerIntervalFromScaled (16742696792179813/200000000000000000:ℚ) (259824468235,261255574128), powerIntervalFromScaled (32030998794812539/200000000000000000:ℚ) (675031024149,677774638887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (38230434602427461/200000000000000000:ℚ) (875804520633,879019684548), powerIntervalFromScaled (52350127036240187/200000000000000000:ℚ) (1390933898700,1395068733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (83747362559199813/200000000000000000:ℚ) (2777227734354,2782586809125), powerIntervalFromScaled (101419065418672539/200000000000000000:ℚ) (3681128121396,3686667969035)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21611047617016,21689746678519), powerIntervalFromScaled (148963697653/102789888000:ℚ) (21958148030344,22039767513756)⟩,⟨powerIntervalFromScaled (84353058239892689/1000000000000000000:ℚ) (262751147663,264193920623), powerIntervalFromScaled (161904029697082257/1000000000000000000:ℚ) (685908188496,688679447188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864)⟩,⟨powerIntervalFromScaled (192523513992117743/1000000000000000000:ℚ) (885066960714,888302065479), powerIntervalFromScaled (264176373991707311/1000000000000000000:ℚ) (1409945915006,1414108378639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (428288861119892689/1000000000000000000:ℚ) (2870963778004,2876360053532), powerIntervalFromScaled (517971177679482257/1000000000000000000:ℚ) (3797904868195,3803441713924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (21958148030344,22039767513756), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22308171553593,22392762483428)⟩,⟨powerIntervalFromScaled (42318661970363277/500000000000000000:ℚ) (264055310496,265503266542), powerIntervalFromScaled (163296251275613283/1000000000000000000:ℚ) (694606080039,697399256697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (194254834611486717/1000000000000000000:ℚ) (896805316504,900065482633), powerIntervalFromScaled (133480157151486723/500000000000000000:ℚ) (1431867058605,1436060899364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (218796587392763277/500000000000000000:ℚ) (2963222006868,2968650396525), powerIntervalFromScaled (528600082442613283/1000000000000000000:ℚ) (3913153297467,3918681881907)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22308171553593,22392762483428), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22661120804651,22748734473195)⟩,⟨powerIntervalFromScaled (84565237588673587/1000000000000000000:ℚ) (263724394696,265171036519), powerIntervalFromScaled (164330491722643939/1000000000000000000:ℚ) (701090186572,703899595629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (371798021/274106368:ℚ) (19083694306472,19141956750760)⟩,⟨powerIntervalFromScaled (196347280520856061/1000000000000000000:ℚ) (911058082383,914348366971), powerIntervalFromScaled (270103479712826413/1000000000000000000:ℚ) (1456746681056,1460975521299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (446648838461973587/1000000000000000000:ℚ) (3053907862544,3059363603819), powerIntervalFromScaled (538981014779543939/1000000000000000000:ℚ) (4026773287354,4032288726530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22661120804651,22748734473195), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23016998384343,23107686350117)⟩,⟨powerIntervalFromScaled (2629242906570911/31250000000000000:ℚ) (261755676502,263194486618), powerIntervalFromScaled (165005603500443707/1000000000000000000:ℚ) (705333161290,708153143246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19083694306472,19141956750760), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (198801978228256293/1000000000000000000:ℚ) (927869865493,931195244355), powerIntervalFromScaled (66798553908113/244140625000000:ℚ) (1484639054261,1488906371384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (14232967283070911/31250000000000000:ℚ) (3142930538622,3148409186111), powerIntervalFromScaled (549112966397243707/1000000000000000000:ℚ) (4138668233304,4144166011339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23016998384343,23107686350117), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23375806876660,23469620962913)⟩,⟨powerIntervalFromScaled (41673960387885967/500000000000000000:ℚ) (258156384089,259580817998), powerIntervalFromScaled (82660228943325983/500000000000000000:ℚ) (707314776962,710139683624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777)⟩,⟨powerIntervalFromScaled (100810017863474017/500000000000000000:ℚ) (947291280728,950656630133), powerIntervalFromScaled (138735747856514033/500000000000000000:ℚ) (1515603269143,1519912376427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (232005317591785967/500000000000000000:ℚ) (3230202811291,3235700229433), powerIntervalFromScaled (279497473348775983/500000000000000000:ℚ) (4248744900822,4254220862422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23375806876660,23469620962913), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (41100343832887231/500000000000000000:ℚ) (252943922030,254347401761), powerIntervalFromScaled (41318486092607281/250000000000000000:ℚ) (707021920228,709846099610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (140849155310762769/500000000000000000:ℚ) (1549703121418,1554057148616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (236157508315987231/500000000000000000:ℚ) (3315640886469,3321153242059), powerIntervalFromScaled (142156495548207281/250000000000000000:ℚ) (4356913291593,4362363634368)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T10Pack4Fast.wy smallRowParametersB2T10Pack4Fast.wz smallRowParametersB2T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7918642273129/8000000000000:ℚ),(6829394273129/8000000000000:ℚ),(-28619/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220042459864017783/250000000000000000:ℚ) (8287405649389,8289748543387)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098)⟩,⟨powerIntervalFromScaled (200673770689176071/250000000000000000:ℚ) (7236478928392,7240001877833), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (174456228044776071/250000000000000000:ℚ) (5889005692492,5893699713880), powerIntervalFromScaled (176601742627059081/200000000000000000:ℚ) (8326773977441,8329068604328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (837540147/2141456000:ℚ) (1353915309109,1366685334562)⟩,⟨powerIntervalFromScaled (182899965902576071/250000000000000000:ℚ) (6313231816146,6317602672515), powerIntervalFromScaled (183300366511139081/200000000000000000:ℚ) (8795726253690,8797424774554)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098), powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652)⟩,⟨powerIntervalFromScaled (893112543912883611/1000000000000000000:ℚ) (8467373774130,8469493745826), powerIntervalFromScaled (1512941106797889/1562500000000000:ℚ) (9536722927988,9537403667529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786)⟩,⟨powerIntervalFromScaled (778108044599483611/1000000000000000000:ℚ) (6912635133370,6916476908890), powerIntervalFromScaled (5399946216270931/6250000000000000:ℚ) (8064195144222,8066806348643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1353915309109,1366685334562), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1754111350197,1768504568913)⟩,⟨powerIntervalFromScaled (809866518786783611/1000000000000000000:ℚ) (7331827519022,7335252400948), powerIntervalFromScaled (1402541792736639/1562500000000000:ℚ) (8530434556246,8532475049615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (904967816314991117/1000000000000000000:ℚ) (8633304638607,8635213978927), powerIntervalFromScaled (976268071837434071/1000000000000000000:ℚ) (9652700780512,9653214212562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (781043032825091117/1000000000000000000:ℚ) (6951042519454,6954847654383), powerIntervalFromScaled (861760087805534071/1000000000000000000:ℚ) (8033563881071,8036211186945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1754111350197,1768504568913), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2209630628095,2225348291323)⟩,⟨powerIntervalFromScaled (809375845166891117/1000000000000000000:ℚ) (7325290975331,7328722639982), powerIntervalFromScaled (893421346489234071/1000000000000000000:ℚ) (8471682785123,8473797348386)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (225582416232827167/250000000000000000:ℚ) (8596290851363,8598247595307), powerIntervalFromScaled (970085002376791743/1000000000000000000:ℚ) (9562864308054,9563507520622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (192687058434602167/250000000000000000:ℚ) (6816624886703,6820556848611), powerIntervalFromScaled (846561338096791743/1000000000000000000:ℚ) (7825913600014,7828800975759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2209630628095,2225348291323), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2721259534124,2737938103197)⟩,⟨powerIntervalFromScaled (198554262712252167/250000000000000000:ℚ) (7124275722878,7127911654316), powerIntervalFromScaled (874834887010291743/1000000000000000000:ℚ) (8213584730511,8216017373132)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (177071585974446319/200000000000000000:ℚ) (8359397127971,8361651545592), powerIntervalFromScaled (949961322772974469/1000000000000000000:ℚ) (9272350711795,9273404866247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2721259534124,2737938103197), powerIntervalFromScaled (762384863/1284873600:ℚ) (3289716853247,3306932886843)⟩,⟨powerIntervalFromScaled (152913260460506319/200000000000000000:ℚ) (6736313654759,6740319495970), powerIntervalFromScaled (842117583717774469/1000000000000000000:ℚ) (7765531682195,7768487322482)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3289716853247,3306932886843), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (399359157337762769/500000000000000000:ℚ) (7183778092908,7187354437176)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768)⟩,⟨powerIntervalFromScaled (427935573077/625000000000:ℚ) (5726684601709,5731490292788), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623)⟩,⟨powerIntervalFromScaled (5350948182377/10000000000000:ℚ) (3984116602348,3989637549642), powerIntervalFromScaled (681447052508401637/1000000000000000000:ℚ) (5686726760061,5691558886617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6144408086545,6158473875232)⟩,⟨powerIntervalFromScaled (159950816399/312500000000:ℚ) (3731957133751,3737496349647), powerIntervalFromScaled (681447052508401637/1000000000000000000:ℚ) (5686726760061,5691558886617)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (547046623201925531/1000000000000000000:ℚ) (4115768299193,4121270066188), powerIntervalFromScaled (186518534849522833/250000000000000000:ℚ) (6497906976922,6502123584612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (400228954400125531/1000000000000000000:ℚ) (2598472806018,2603747595507), powerIntervalFromScaled (149058689037922833/250000000000000000:ℚ) (4671776389124,4677129512966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6144408086545,6158473875232), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (347473949869625531/1000000000000000000:ℚ) (2110455227013,2115401419740), powerIntervalFromScaled (143232082544197833/250000000000000000:ℚ) (4405514801077,4410952311462)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291)⟩,⟨powerIntervalFromScaled (417789290661965929/1000000000000000000:ℚ) (2767984019969,2773339170799), powerIntervalFromScaled (676030626402216389/1000000000000000000:ℚ) (5620330173884,5625205292247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492)⟩,⟨powerIntervalFromScaled (279737126341865929/1000000000000000000:ℚ) (1533851020296,1538184307591), powerIntervalFromScaled (528802807794316389/1000000000000000000:ℚ) (3915362144845,3920890520582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9954182747957,9954397361215)⟩,⟨powerIntervalFromScaled (191107782369565929/1000000000000000000:ℚ) (875505215393,878719732487), powerIntervalFromScaled (475865195561216389/1000000000000000000:ℚ) (3352383742969,3357901498510)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (59988330150680919/200000000000000000:ℚ) (1699636354540,1704174794310), powerIntervalFromScaled (154826600550223929/250000000000000000:ℚ) (4940237403324,4945482324167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (35266972240240919/200000000000000000:ℚ) (777745168676,780739837749), powerIntervalFromScaled (120179884598598929/250000000000000000:ℚ) (3402833690398,3408357874306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9954182747957,9954397361215), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (8928994554980919/200000000000000000:ℚ) (103008444192,103720109688), powerIntervalFromScaled (97923332034448929/250000000000000000:ℚ) (2517327107390,2522557599069)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (48544194987832217/250000000000000000:ℚ) (896275039558,899534078567), powerIntervalFromScaled (576842978017349031/1000000000000000000:ℚ) (4449886520371,4455311610586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (22893415034732217/250000000000000000:ℚ) (296510250143,298084172776), powerIntervalFromScaled (453530481914749031/1000000000000000000:ℚ) (3123405758393,3128879710718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (453519761/377904000:ℚ) (14720929056753,14747804334937)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (322548121592649031/1000000000000000000:ℚ) (1891470089096,1896215610470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199)⟩,⟨powerIntervalFromScaled (229657957620657401/1000000000000000000:ℚ) (1147373582974,1151117775610), powerIntervalFromScaled (11177489650464279/25000000000000000:ℚ) (3058444615937,3063901618058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (140044036045557401/1000000000000000000:ℚ) (554063128556,556480416666), powerIntervalFromScaled (8627051476824279/25000000000000000:ℚ) (2089109671440,2094037869399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14720929056753,14747804334937), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16066854336841,16102830751995)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4129294890386779/25000000000000000:ℚ) (706378911334,709201493230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (97696179158078051/500000000000000000:ℚ) (904544663117,907821225807), powerIntervalFromScaled (107434656229673721/250000000000000000:ℚ) (2885277523575,2890679070491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (60197328729078051/500000000000000000:ℚ) (443538551311,445622807529), powerIntervalFromScaled (85168290943473721/250000000000000000:ℚ) (2049946867641,2054841193886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16066854336841,16102830751995), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33451441785148721/250000000000000000:ℚ) (518125132364,520438144415)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872)⟩,⟨powerIntervalFromScaled (82466430806955069/500000000000000000:ℚ) (704875595294,707694438916), powerIntervalFromScaled (104079447634243507/250000000000000000:ℚ) (2753648145982,2758997119278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (53095992092855069/500000000000000000:ℚ) (368723693004,370559377963), powerIntervalFromScaled (85452204643393507/250000000000000000:ℚ) (2060011800228,2064914938313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963), powerIntervalFromScaled (3473725537/2569747200:ℚ) (18946055782949,19003249162083)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (80797050603594931/500000000000000000:ℚ) (683976698882,686743067878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (138360235187340637/1000000000000000000:ℚ) (544286971144,546676251433), powerIntervalFromScaled (406902393235555777/1000000000000000000:ℚ) (2662487203936,2667794240921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (97529741997640637/1000000000000000000:ℚ) (325323129244,327004359574), powerIntervalFromScaled (348566687250755777/1000000000000000000:ℚ) (2120230080205,2125184404608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (18946055782949,19003249162083), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20479916564507,20549284843391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (202613161913859363/1000000000000000000:ℚ) (954166345951,957545700161)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582)⟩,⟨powerIntervalFromScaled (94901599076407219/500000000000000000:ℚ) (866723677237,869919147856), powerIntervalFromScaled (66669665771700187/200000000000000000:ℚ) (1985410444441,1990246484568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (79275937622657219/500000000000000000:ℚ) (665110391799,667828563121), powerIntervalFromScaled (58562889370160187/200000000000000000:ℚ) (1640533823466,1645002051124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20479916564507,20549284843391), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21270535103352,21346394937114)⟩,⟨powerIntervalFromScaled (1003674514119813/200000000000000000:ℚ) (4129740468,4178447665), powerIntervalFromScaled (79210058800192781/500000000000000000:ℚ) (664297127388,667013203078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (181601716847817743/1000000000000000000:ℚ) (812172402768,815246495528), powerIntervalFromScaled (164810436344286723/500000000000000000:ℚ) (1952824209902,1957629625593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (160347559222817743/1000000000000000000:ℚ) (676225845593,678972509781), powerIntervalFromScaled (149301074811836723/500000000000000000:ℚ) (1688477412548,1693002836250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21270535103352,21346394937114), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22076991150393,22159616570894)⟩,⟨powerIntervalFromScaled (7938015620763277/500000000000000000:ℚ) (22492374972,22699686185), powerIntervalFromScaled (173888935410882257/1000000000000000000:ℚ) (761920502680,764877899113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101)⟩,⟨powerIntervalFromScaled (174419431686756061/1000000000000000000:ℚ) (765343850203,768309351492), powerIntervalFromScaled (10216253437804089/31250000000000000:ℚ) (1929321803835,1934104624451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (163581902313856061/1000000000000000000:ℚ) (696395020920,699192685121), powerIntervalFromScaled (4778560459328607/15625000000000000:ℚ) (1748950664274,1753545313575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22076991150393,22159616570894), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22899318102505,22988986553906)⟩,⟨powerIntervalFromScaled (803837737014661/31250000000000000:ℚ) (45758159010,46130585296), powerIntervalFromScaled (188355699793743939/1000000000000000000:ℚ) (857013413110,860187666652)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (162626339782062769/500000000000000000:ℚ) (1914857208600,1919625908999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (157249789027362769/500000000000000000:ℚ) (1822419696896,1827094219876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22899318102505,22988986553906), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (17275905125137231/500000000000000000:ℚ) (70643180332,71171622275), powerIntervalFromScaled (100906237907975983/500000000000000000:ℚ) (948622231130,951990297594)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206689504095617783/250000000000000000:ℚ) (7557984007962,7561168874262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215041898427942783/250000000000000000:ℚ) (8011725066859,8014398004413)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (134941580241501071/250000000000000000:ℚ) (4035410838633,4040925079465), powerIntervalFromScaled (148149204237259081/200000000000000000:ℚ) (6429727909904,6434002394692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (174456228044776071/250000000000000000:ℚ) (5889005692492,5893699713880), powerIntervalFromScaled (176601742627059081/200000000000000000:ℚ) (8326773977441,8329068604328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2783173928259,2799936224021)⟩,⟨powerIntervalFromScaled (147068693666101071/250000000000000000:ℚ) (4580276051829,4585660817225), powerIntervalFromScaled (159052189334139081/200000000000000000:ℚ) (7138060888275,7141683081164)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (614068421271983611/1000000000000000000:ℚ) (4878867361881,4884138996950), powerIntervalFromScaled (4413979036082181/6250000000000000:ℚ) (5993774037329,5998392398242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786)⟩,⟨powerIntervalFromScaled (778108044599483611/1000000000000000000:ℚ) (6912635133370,6916476908890), powerIntervalFromScaled (5399946216270931/6250000000000000:ℚ) (8064195144222,8066806348643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2783173928259,2799936224021), powerIntervalFromScaled (894817157/1511616000:ℚ) (3273284181608,3290491577637)⟩,⟨powerIntervalFromScaled (657667817914383611/1000000000000000000:ℚ) (5397102212829,5402113139646), powerIntervalFromScaled (2358440266988903/3125000000000000:ℚ) (6608782990281,6612903183705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (697915028969734071/1000000000000000000:ℚ) (5890124958157,5894818185968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (781043032825091117/1000000000000000000:ℚ) (6951042519454,6954847654383), powerIntervalFromScaled (861760087805534071/1000000000000000000:ℚ) (8033563881071,8036211186945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3273284181608,3290491577637), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3805749947285,3823050317929)⟩,⟨powerIntervalFromScaled (649605642506291117/1000000000000000000:ℚ) (5300014372353,5305080066022), powerIntervalFromScaled (741504063348134071/1000000000000000000:ℚ) (6439413813681,6443680142095)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (155901192664727167/250000000000000000:ℚ) (4990781924916,4996003982102), powerIntervalFromScaled (332686398751934799/500000000000000000:ℚ) (5490414787152,5495370600698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528)⟩,⟨powerIntervalFromScaled (198616331153977167/250000000000000000:ℚ) (7127553527742,7131186196091), powerIntervalFromScaled (417083049411384799/500000000000000000:ℚ) (7657861465966,7660937077677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3805749947285,3823050317929), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4087989473603,4105193821851)⟩,⟨powerIntervalFromScaled (164372869745902167/250000000000000000:ℚ) (5394972634971,5399984791423), powerIntervalFromScaled (351413857908634799/500000000000000000:ℚ) (5951244386595,5955893795887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (612912544423782431/1000000000000000000:ℚ) (4865357850676,4870635210978), powerIntervalFromScaled (653088709093391743/1000000000000000000:ℚ) (5341889496252,5346931893525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2718780286048,2735455365528), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (785461852578282431/1000000000000000000:ℚ) (7008995868155,7012745112358), powerIntervalFromScaled (823919921214991743/1000000000000000000:ℚ) (7519831659921,7523057738307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4087989473603,4105193821851), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4380962930246,4397970888627)⟩,⟨powerIntervalFromScaled (642927391145882431/1000000000000000000:ℚ) (5220021268476,5225130078235), powerIntervalFromScaled (686999002459491743/1000000000000000000:ℚ) (5755043484970,5759830159719)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (114478357881626319/200000000000000000:ℚ) (4399444337215,4404883494666), powerIntervalFromScaled (646102710398474469/1000000000000000000:ℚ) (5258007098122,5263095661760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4380962930246,4397970888627), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4999292176516,5015590767130)⟩,⟨powerIntervalFromScaled (118740102854766319/200000000000000000:ℚ) (4642582251609,4647945766408), powerIntervalFromScaled (676147244105574469/1000000000000000000:ℚ) (5621757083103,5626631289894)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (303209503524212769/500000000000000000:ℚ) (4789687145489,4794995526877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4999292176516,5015590767130), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (313880391174312769/500000000000000000:ℚ) (5039808996684,5045008140945)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213)⟩,⟨powerIntervalFromScaled (3623553941787/10000000000000:ℚ) (2244809104683,2249861226064), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623)⟩,⟨powerIntervalFromScaled (5350948182377/10000000000000:ℚ) (3984116602348,3989637549642), powerIntervalFromScaled (681447052508401637/1000000000000000000:ℚ) (5686726760061,5691558886617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7910495987589,7919205838298)⟩,⟨powerIntervalFromScaled (1678847080851/5000000000000:ℚ) (2006668500529,2011524083903), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (236195135229125531/1000000000000000000:ℚ) (1195760043638,1199587570376), powerIntervalFromScaled (105749852213922833/250000000000000000:ℚ) (2818934147081,2824310352476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (400228954400125531/1000000000000000000:ℚ) (2598472806018,2603747595507), powerIntervalFromScaled (149058689037922833/250000000000000000:ℚ) (4671776389124,4677129512966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7910495987589,7919205838298), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9633103894711,9634794567043)⟩,⟨powerIntervalFromScaled (177657006165525531/1000000000000000000:ℚ) (786342491985,789357206539), powerIntervalFromScaled (99079885018097833/250000000000000000:ℚ) (2561204752626,2566459678375)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (129315125460265929/1000000000000000000:ℚ) (492737922928,494975019166), powerIntervalFromScaled (364147965203016389/1000000000000000000:ℚ) (2261171457944,2266235637774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492)⟩,⟨powerIntervalFromScaled (279737126341865929/1000000000000000000:ℚ) (1533851020296,1538184307591), powerIntervalFromScaled (528802807794316389/1000000000000000000:ℚ) (3915362144845,3920890520582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9633103894711,9634794567043), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11528927303276,11536667017654)⟩,⟨powerIntervalFromScaled (32880816725665929/1000000000000000000:ℚ) (65673054693,66171581584), powerIntervalFromScaled (305352634850816389/1000000000000000000:ℚ) (1744952432211,1749542603076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (8928994554980919/200000000000000000:ℚ) (103008444192,103720109688), powerIntervalFromScaled (82538854236298929/250000000000000000:ℚ) (1957486688745,1962296536109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (35266972240240919/200000000000000000:ℚ) (777745168676,780739837749), powerIntervalFromScaled (120179884598598929/250000000000000000:ℚ) (3402833690398,3408357874306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11528927303276,11536667017654), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58554718151473929/250000000000000000:ℚ) (1181064781399,1184867316728)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (18794354394032217/250000000000000000:ℚ) (221788973974,223063702744), powerIntervalFromScaled (3737581557270421/15625000000000000:ℚ) (1218254265971,1222119521247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546)⟩,⟨powerIntervalFromScaled (48815497543132217/250000000000000000:ℚ) (903656599044,906931285371), powerIntervalFromScaled (11568361874606467/31250000000000000:ℚ) (2316579676088,2321683373100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14708853659897,14735649852735)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3135972476931467/31250000000000000:ℚ) (339267404390,340999160871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (57926164711802381/1000000000000000000:ℚ) (151121111900,152077445871), powerIntervalFromScaled (235555225114349031/1000000000000000000:ℚ) (1190995370934,1194814824645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (165037556193002381/1000000000000000000:ℚ) (705534182386,708354664302), powerIntervalFromScaled (354951045152049031/1000000000000000000:ℚ) (2177628392163,2182629106883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14708853659897,14735649852735), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15859998669954,15894540333116)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130670490230397619/1000000000000000000:ℚ) (500357166424,502617249445)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (47283957031157401/1000000000000000000:ℚ) (112093084669,112853160630), powerIntervalFromScaled (5965562627726779/25000000000000000:ℚ) (1213889186140,1217747169383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (140044036045557401/1000000000000000000:ℚ) (554063128556,556480416666), powerIntervalFromScaled (8627051476824279/25000000000000000:ℚ) (2089109671440,2094037869399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15859998669954,15894540333116), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17057059568296,17100076517171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167922976576542599/1000000000000000000:ℚ) (723762423222,726627884472)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (46185976657778051/500000000000000000:ℚ) (300322145094,301910498592), powerIntervalFromScaled (97819549768125337/500000000000000000:ℚ) (906226222388,909506334391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175)⟩,⟨powerIntervalFromScaled (88718242487678051/500000000000000000:ℚ) (784906436307,787917812465), powerIntervalFromScaled (143901658853775337/500000000000000000:ℚ) (1599382366799,1603799819938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17057059568296,17100076517171), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17672867926859,17720402185702)⟩,⟨powerIntervalFromScaled (9042301035624663/500000000000000000:ℚ) (27244878798,27488063680), powerIntervalFromScaled (68340643838671949/500000000000000000:ℚ) (534594709766,536955961003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (93790213544230871/1000000000000000000:ℚ) (307132778316,308746733805), powerIntervalFromScaled (50160731431573721/250000000000000000:ℚ) (940542661280,943894190285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (170811004507430871/1000000000000000000:ℚ) (742155686917,745065832749), powerIntervalFromScaled (71286752973248721/250000000000000000:ℚ) (1577705057707,1582095125469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17672867926859,17720402185702), powerIntervalFromScaled (100510561/75580800:ℚ) (18300225892391,18352467036258)⟩,⟨powerIntervalFromScaled (6698897965301279/250000000000000000:ℚ) (48594129225,48985204893), powerIntervalFromScaled (149471425683669129/1000000000000000000:ℚ) (609816016084,612388187044)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (48467142974755069/500000000000000000:ℚ) (322404225171,324074766058), powerIntervalFromScaled (207373579655293339/1000000000000000000:ℚ) (987341300494,990787193211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987)⟩,⟨powerIntervalFromScaled (82780986401205069/500000000000000000:ℚ) (708836019266,711664700831), powerIntervalFromScaled (283874436584593339/1000000000000000000:ℚ) (1567353600423,1571730433049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18300225892391,18352467036258), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18939156293023,18996296207296)⟩,⟨powerIntervalFromScaled (34135478225606661/1000000000000000000:ℚ) (69394016540,69914991119), powerIntervalFromScaled (80449402864244931/500000000000000000:ℚ) (679649940301,682405325917)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (101816730936286437/1000000000000000000:ℚ) (346584641429,348342562847), powerIntervalFromScaled (53960515022143507/250000000000000000:ℚ) (1047247474033,1050809298661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (161700802607686437/1000000000000000000:ℚ) (684641470205,687409523042), powerIntervalFromScaled (70998881673168507/250000000000000000:ℚ) (1568337638235,1572715733450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18939156293023,18996296207296), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19589681631340,19651914482828)⟩,⟨powerIntervalFromScaled (10023534074956493/250000000000000000:ℚ) (87933982149,88562584387), powerIntervalFromScaled (170951814859713563/1000000000000000000:ℚ) (743056255741,745968571617)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071)⟩,⟨powerIntervalFromScaled (134273169218140637/1000000000000000000:ℚ) (520790926609,523111799681), powerIntervalFromScaled (9774849964327167/50000000000000000:ℚ) (905257676659,908535744901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16586977306956,16626616835008)⟩,⟨powerIntervalFromScaled (189653638924440637/1000000000000000000:ℚ) (865718764490,868912047002), powerIntervalFromScaled (12747893561612167/50000000000000000:ℚ) (1338137371906,1342193410884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19589681631340,19651914482828), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19919299347584,19984152185476)⟩,⟨powerIntervalFromScaled (3761189656037833/50000000000000000:ℚ) (221990357286,223265938591), powerIntervalFromScaled (146099896122359363/1000000000000000000:ℚ) (589680605969,592197766324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (138454165260406937/1000000000000000000:ℚ) (544830859252,547221704649), powerIntervalFromScaled (50155947956641903/250000000000000000:ℚ) (940410663354,943761921317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16586977306956,16626616835008), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104)⟩,⟨powerIntervalFromScaled (189242984592206937/1000000000000000000:ℚ) (862961433730,866148703359), powerIntervalFromScaled (63902148561641903/250000000000000000:ℚ) (1343166681886,1347230360202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19919299347584,19984152185476), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20251824094145,20319346302992)⟩,⟨powerIntervalFromScaled (19405902454058097/250000000000000000:ℚ) (232490933795,233810591498), powerIntervalFromScaled (149614768396593063/1000000000000000000:ℚ) (610676877421,613251377681)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962)⟩,⟨powerIntervalFromScaled (28615457430879753/200000000000000000:ℚ) (571814268441,574281749670), powerIntervalFromScaled (25773759333782741/125000000000000000:ℚ) (979059645150,982489087129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700)⟩,⟨powerIntervalFromScaled (37837254036119753/200000000000000000:ℚ) (862580847507,865767286153), powerIntervalFromScaled (32076515526045241/125000000000000000:ℚ) (1350934610180,1355010031965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20251824094145,20319346302992), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20587258596562,20657499838320)⟩,⟨powerIntervalFromScaled (9959202056904759/125000000000000000:ℚ) (241583165561,242940407859), powerIntervalFromScaled (30555795556280247/200000000000000000:ℚ) (629778658511,632404377528)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (5925756925920963/40000000000000000:ℚ) (601862069639,604412631897), powerIntervalFromScaled (212197090751855777/1000000000000000000:ℚ) (1021324341355,1024836650925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17193836069294,17237847358700), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (7579389906672963/40000000000000000:ℚ) (864584406028,867775216462), powerIntervalFromScaled (257969579102355777/1000000000000000000:ℚ) (1361464947686,1365556181716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20587258596562,20657499838320), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20925605561778,20998615774147)⟩,⟨powerIntervalFromScaled (81372673624444223/1000000000000000000:ℚ) (249203071135,250591412751), powerIntervalFromScaled (6223649972811037/40000000000000000:ℚ) (646913324294,649584242902)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581)⟩,⟨powerIntervalFromScaled (76827718726457219/500000000000000000:ℚ) (635102947605,637742786021), powerIntervalFromScaled (3416344712892311/15625000000000000:ℚ) (1067330808007,1070930326900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915)⟩,⟨powerIntervalFromScaled (95069823109757219/500000000000000000:ℚ) (868985691692,872186081220), powerIntervalFromScaled (8115064271306497/31250000000000000:ℚ) (1374786665193,1378897727236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20925605561778,20998615774147), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21266867678410,21342697073198)⟩,⟨powerIntervalFromScaled (80780920377629/976562500000000:ℚ) (255297666346,256710628062), powerIntervalFromScaled (79025165604392781/500000000000000000:ℚ) (662016352366,664726542901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986)⟩,⟨powerIntervalFromScaled (31922634215847461/200000000000000000:ℚ) (671672778487,674407805132), powerIntervalFromScaled (45107637639360187/200000000000000000:ℚ) (1117211050818,1120901747288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17812226486989,17860797298915), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (38230434602427461/200000000000000000:ℚ) (875804520633,879019684548), powerIntervalFromScaled (52350127036240187/200000000000000000:ℚ) (1390933898700,1395068733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21266867678410,21342697073198), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21611047617016,21689746678519)⟩,⟨powerIntervalFromScaled (16742696792179813/200000000000000000:ℚ) (259824468235,261255574128), powerIntervalFromScaled (32030998794812539/200000000000000000:ℚ) (675031024149,677774638887)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515)⟩,⟨powerIntervalFromScaled (166018442627017743/1000000000000000000:ℚ) (711714068152,714549878018), powerIntervalFromScaled (232874651422207311/1000000000000000000:ℚ) (1171102645637,1174888082378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864)⟩,⟨powerIntervalFromScaled (192523513992117743/1000000000000000000:ℚ) (885066960714,888302065479), powerIntervalFromScaled (264176373991707311/1000000000000000000:ℚ) (1409945915006,1414108378639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21611047617016,21689746678519), powerIntervalFromScaled (148963697653/102789888000:ℚ) (21958148030344,22039767513756)⟩,⟨powerIntervalFromScaled (84353058239892689/1000000000000000000:ℚ) (262751147663,264193920623), powerIntervalFromScaled (161904029697082257/1000000000000000000:ℚ) (685908188496,688679447188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (172872549037286717/1000000000000000000:ℚ) (755375413739,758317249852), powerIntervalFromScaled (120328306483486723/500000000000000000:ℚ) (1229148370015,1233031671740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18442171647907,18495492076864), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (194254834611486717/1000000000000000000:ℚ) (896805316504,900065482633), powerIntervalFromScaled (133480157151486723/500000000000000000:ℚ) (1431867058605,1436060899364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (21958148030344,22039767513756), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22308171553593,22392762483428)⟩,⟨powerIntervalFromScaled (42318661970363277/500000000000000000:ℚ) (264055310496,265503266542), powerIntervalFromScaled (163296251275613283/1000000000000000000:ℚ) (694606080039,697399256697)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469)⟩,⟨powerIntervalFromScaled (152712274249956061/1000000000000000000:ℚ) (629374038671,631998681913), powerIntervalFromScaled (4447025086259857/15625000000000000:ℚ) (1573330991137,1577715478841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (163581902313856061/1000000000000000000:ℚ) (696395020920,699192685121), powerIntervalFromScaled (4778560459328607/15625000000000000:ℚ) (1748950664274,1753545313575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22308171553593,22392762483428), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23016998384343,23107686350117)⟩,⟨powerIntervalFromScaled (1526276497014661/31250000000000000:ℚ) (117566801215,118355501718), powerIntervalFromScaled (200225679414843939/1000000000000000000:ℚ) (937665575886,941011190780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (151857455086412769/500000000000000000:ℚ) (1731196459113,1735771116234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (157249789027362769/500000000000000000:ℚ) (1822419696896,1827094219876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23016998384343,23107686350117), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (23159919217037231/500000000000000000:ℚ) (108745642644,109488015277), powerIntervalFromScaled (100906237907975983/500000000000000000:ℚ) (948622231130,951990297594)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T11Pack4Fast.wy smallRowParametersB2T11Pack4Fast.wz smallRowParametersB2T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7141062273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3223470273129/8000000000000:ℚ)):ℝ)*|v|^p+(((107147/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7898293273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3339733273129/8000000000000:ℚ)):ℝ)*|v|^p+(((1161/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6767260273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6495564273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-4084/15625:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7918642273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6829394273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-28619/62500:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB2T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB2T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
