-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_26_27_28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:22.961246+00:00
-- url     : https://prove2.me/submissions/36c29a8b-5b82-4964-9953-6cb825113bec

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

def smallRowParametersB8T26Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7097266273129/8000000000000:ℚ),(5730026273129/8000000000000:ℚ),(-40099/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672)⟩,⟨powerIntervalFromScaled (101413345795111771/125000000000000000:ℚ) (7371008060776,7374237255236), powerIntervalFromScaled (451079148623115701/500000000000000000:ℚ) (8605383840893,8607239966107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (51477517/151161600:ℚ) (945073709881,955309113790)⟩,⟨powerIntervalFromScaled (97913156643636771/125000000000000000:ℚ) (7002861747201,7006445103869), powerIntervalFromScaled (438375593426165701/500000000000000000:ℚ) (8254159542637,8256433925747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (168286597180587449/200000000000000000:ℚ) (7773647147306,7776458831717), powerIntervalFromScaled (29042858175844279/31250000000000000:ℚ) (8986638729362,8988017583934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (945073709881,955309113790), powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621)⟩,⟨powerIntervalFromScaled (162500576429507449/200000000000000000:ℚ) (7386865477050,7390078814219), powerIntervalFromScaled (28173867017400529/31250000000000000:ℚ) (8597112368683,8598978583786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (143114342711767449/200000000000000000:ℚ) (6137341711765,6141645522806), powerIntervalFromScaled (1597204175006869/1953125000000000:ℚ) (7456801777871,7459944598123)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639)⟩,⟨powerIntervalFromScaled (169338012374018207/200000000000000000:ℚ) (7844595343439,7847330313990), powerIntervalFromScaled (890930720732957037/1000000000000000000:ℚ) (8449608067801,8451652287820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (148656729660238207/200000000000000000:ℚ) (6487108690094,6491141151236), powerIntervalFromScaled (794329296749057037/1000000000000000000:ℚ) (7147090598585,7150538434422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (877677131847833409/1000000000000000000:ℚ) (8266878674703,8269138279817), powerIntervalFromScaled (921298773459216351/1000000000000000000:ℚ) (8872999231156,8874522816522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227)⟩,⟨powerIntervalFromScaled (849350747156733409/1000000000000000000:ℚ) (7880580462533,7883276171281), powerIntervalFromScaled (892608052012916351/1000000000000000000:ℚ) (8472823112790,8474839560647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (739406296896133409/1000000000000000000:ℚ) (6437804710803,6441877094861), powerIntervalFromScaled (789497266355916351/1000000000000000000:ℚ) (7083758779344,7087266642468)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227), powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356)⟩,⟨powerIntervalFromScaled (424127524201670491/500000000000000000:ℚ) (7865755132170,7868467044804), powerIntervalFromScaled (890574634782727123/1000000000000000000:ℚ) (8444682250735,8446732351754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (365856207461870491/500000000000000000:ℚ) (6340321208400,6344470929228), powerIntervalFromScaled (780887843661727123/1000000000000000000:ℚ) (6971358329444,6974970723419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (54346433855757877/62500000000000000:ℚ) (8155355266694,8157743486975), powerIntervalFromScaled (912193244896085881/1000000000000000000:ℚ) (8745367580921,8747051227512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756)⟩,⟨powerIntervalFromScaled (52714279678270377/62500000000000000:ℚ) (7800553901096,7803336601025), powerIntervalFromScaled (884860246031685881/1000000000000000000:ℚ) (8365757531697,8367901298388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (45014370032064127/62500000000000000:ℚ) (6195708222871,6199968698337), powerIntervalFromScaled (768533579459585881/1000000000000000000:ℚ) (6811058538493,6814815500600)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (859285396425331759/1000000000000000000:ℚ) (8015400796683,8017947321836), powerIntervalFromScaled (180308209413455327/200000000000000000:ℚ) (8596796648673,8598663248678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794)⟩,⟨powerIntervalFromScaled (834900578368131759/1000000000000000000:ℚ) (7685770373599,7688675787548), powerIntervalFromScaled (175099942909555327/200000000000000000:ℚ) (8236978634150,8239272934626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (704990569419931759/1000000000000000000:ℚ) (6005409448153,6009808268606), powerIntervalFromScaled (150494365972975327/200000000000000000:ℚ) (6604415614407,6608350934750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (211233779055818289/250000000000000000:ℚ) (7820888496631,7823649203389), powerIntervalFromScaled (886863809010929659/1000000000000000000:ℚ) (8393403359881,8395514438275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796)⟩,⟨powerIntervalFromScaled (205676407000143289/250000000000000000:ℚ) (7522562141071,7525637796540), powerIntervalFromScaled (862533896006029659/1000000000000000000:ℚ) (8059641029338,8062137889597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796), powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641)⟩,⟨powerIntervalFromScaled (77786143953325459/100000000000000000:ℚ) (6931981585137,6935629986131), powerIntervalFromScaled (853490747891574121/1000000000000000000:ℚ) (7936675831206,7939309867060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (404430670959762769/500000000000000000:ℚ) (7338621401172,7341882829885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (1696007410121/5000000000000:ℚ) (2065719664571,2070402975499), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (73614295592513229/125000000000000000:ℚ) (4619250149428,4624375891698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (317845356701602759/1000000000000000000:ℚ) (1878773941578,1883289922364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152017455325741463/500000000000000000:ℚ) (1760890611786,1765287484996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (445538790480802759/1000000000000000000:ℚ) (3074849289512,3080060701715)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18601747586546,18654784312261)⟩,⟨powerIntervalFromScaled (62670783109874001/1000000000000000000:ℚ) (175897688100,176921164347), powerIntervalFromScaled (334916540036097333/1000000000000000000:ℚ) (2027764909216,2032416289922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16283924800981,16320387273764)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137644609512925999/1000000000000000000:ℚ) (554235863403,556542804911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (189454724649274001/1000000000000000000:ℚ) (883254619314,886337753770), powerIntervalFromScaled (446649801934897333/1000000000000000000:ℚ) (3086040464355,3091254717907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18601747586546,18654784312261), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (65085153568560057/500000000000000000:ℚ) (510886870018,513073373810), powerIntervalFromScaled (105844474524305251/250000000000000000:ℚ) (2854319457960,2859462663075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16283924800981,16320387273764), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38986737908730251/250000000000000000:ℚ) (664940525957,667533685999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (120531143247060057/500000000000000000:ℚ) (1255169368049,1258915320736), powerIntervalFromScaled (129263717034230251/250000000000000000:ℚ) (3820598637544,3825880847239)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429)⟩,⟨powerIntervalFromScaled (12245698890985683/62500000000000000:ℚ) (927642037195,930814575091), powerIntervalFromScaled (510387930604401391/1000000000000000000:ℚ) (3748950893537,3754236097492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206731152653301391/1000000000000000000:ℚ) (1003164020256,1006481721939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (18054138473473183/62500000000000000:ℚ) (1634217815546,1638474024978), powerIntervalFromScaled (583887184823101391/1000000000000000000:ℚ) (4561843533985,4566987583423)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23287074554932,23377547443974)⟩,⟨powerIntervalFromScaled (8102776797808559/25000000000000000:ℚ) (1933042989975,1937610187570), powerIntervalFromScaled (247205532222939859/500000000000000000:ℚ) (3578999674868,3584284047262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162)⟩,⟨powerIntervalFromScaled (571332323073559/25000000000000000:ℚ) (40380621613,40701492281), powerIntervalFromScaled (85898413982339859/500000000000000000:ℚ) (765781120246,768611690817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (9925014363853559/25000000000000000:ℚ) (2598665445623,2603698785121), powerIntervalFromScaled (278509156759389859/500000000000000000:ℚ) (4258884264812,4264107432045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23287074554932,23377547443974), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (358134474595493181/1000000000000000000:ℚ) (2236042907510,2240857419594), powerIntervalFromScaled (267088615999517129/500000000000000000:ℚ) (4006548524497,4011814049528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500)⟩,⟨powerIntervalFromScaled (38130402722993181/1000000000000000000:ℚ) (85207623526,85792655412), powerIntervalFromScaled (96019550936417129/500000000000000000:ℚ) (900884945528,904003965790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (420210895145193181/1000000000000000000:ℚ) (2823227595782,2828359257980), powerIntervalFromScaled (292676554658467129/500000000000000000:ℚ) (4578559965197,4583698790149)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287)⟩,⟨powerIntervalFromScaled (391689605897256541/1000000000000000000:ℚ) (2548110253042,2553117694954), powerIntervalFromScaled (143377418097857311/250000000000000000:ℚ) (4444057008665,4449235359360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069)⟩,⟨powerIntervalFromScaled (52383474868256541/1000000000000000000:ℚ) (135415617805,136254708994), powerIntervalFromScaled (52819679167407311/250000000000000000:ℚ) (1035515378767,1038892724139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (442422399383756541/1000000000000000000:ℚ) (3043526334853,3048729482711), powerIntervalFromScaled (153177983432157311/250000000000000000:ℚ) (4894039878872,4899064022395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (42476697310122663/100000000000000000:ℚ) (2867990361293,2873138487461), powerIntervalFromScaled (612397607199553797/1000000000000000000:ℚ) (4890377934691,4895403580592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400)⟩,⟨powerIntervalFromScaled (6560069497232663/100000000000000000:ℚ) (188020797306,189096714786), powerIntervalFromScaled (229502441417753797/1000000000000000000:ℚ) (1168343319209,1171950771243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (46362291373682663/100000000000000000:ℚ) (3258588507056,3263839316776), powerIntervalFromScaled (639081186808153797/1000000000000000000:ℚ) (5204290765746,5209173631254)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490)⟩,⟨powerIntervalFromScaled (114339361718604879/250000000000000000:ℚ) (3194550594794,3199789406891), powerIntervalFromScaled (325415339595198209/500000000000000000:ℚ) (5344448380834,5349258619711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711)⟩,⟨powerIntervalFromScaled (19442663440579879/250000000000000000:ℚ) (240999218899,242291915398), powerIntervalFromScaled (123348754506248209/500000000000000000:ℚ) (1298198974347,1302010325409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (120950170237229879/250000000000000000:ℚ) (3467512772545,3472790337469), powerIntervalFromScaled (332223871828998209/500000000000000000:ℚ) (5508341346066,5513059977514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (244726118127837231/500000000000000000:ℚ) (3526757512811,3532039325820), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (44441160237937231/500000000000000000:ℚ) (292833397649,294321785274), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (251472166454737231/500000000000000000:ℚ) (3669462472904,3674748696385), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T26Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T26Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (112336148147860057/500000000000000000:ℚ) (1132648560451,1136196419583), powerIntervalFromScaled (744173710116702759/1000000000000000000:ℚ) (6498443301322,6502466508333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (169925963268710057/500000000000000000:ℚ) (2071500431014,2076188516724), powerIntervalFromScaled (815017819392702759/1000000000000000000:ℚ) (7420242000393,7423421801875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (193179821151610057/500000000000000000:ℚ) (2497689407694,2502669585489), powerIntervalFromScaled (850364095063102759/1000000000000000000:ℚ) (7894299357636,7896980036179)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (65819066198861771/125000000000000000:ℚ) (3923400728515,3928675280930), powerIntervalFromScaled (322083584000115701/500000000000000000:ℚ) (5264816735246,5269668893665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969)⟩,⟨powerIntervalFromScaled (81646782878899271/125000000000000000:ℚ) (5372544367838,5377339408775), powerIntervalFromScaled (379560975375515701/500000000000000000:ℚ) (6689730014598,6693592806129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2457540248862,2473339545814)⟩,⟨powerIntervalFromScaled (138870442445647449/200000000000000000:ℚ) (5873676422244,5878165958824), powerIntervalFromScaled (46670460086754901/62500000000000000:ℚ) (6530997626041,6534994096556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837)⟩,⟨powerIntervalFromScaled (147898664385187449/200000000000000000:ℚ) (6438910013383,6442981508365), powerIntervalFromScaled (49534430904823651/62500000000000000:ℚ) (7123761058427,7127231100553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (140281061912146751/250000000000000000:ℚ) (4304755625221,4309968748324), powerIntervalFromScaled (9656506386501827/15625000000000000:ℚ) (4955967493858,4960965637192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2457540248862,2473339545814), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133)⟩,⟨powerIntervalFromScaled (174837188407746751/250000000000000000:ℚ) (5935433334856,5939880865536), powerIntervalFromScaled (2930926135385613/3906250000000000:ℚ) (6576846423942,6580804844787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (185829968673371751/250000000000000000:ℚ) (6487569898445,6491601983588), powerIntervalFromScaled (12427429249645577/15625000000000000:ℚ) (7160563138935,7163998101114)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (111353213846038207/200000000000000000:ℚ) (4256071242230,4261295002406), powerIntervalFromScaled (612271104391557037/1000000000000000000:ℚ) (4888904404112,4893930653446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566)⟩,⟨powerIntervalFromScaled (140169834415478207/200000000000000000:ℚ) (5954018020440,5958452729238), powerIntervalFromScaled (750438282511457037/1000000000000000000:ℚ) (6578396071732,6582353198503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (148656729660238207/200000000000000000:ℚ) (6487108690094,6491141151236), powerIntervalFromScaled (794329296749057037/1000000000000000000:ℚ) (7147090598585,7150538434422)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3045964530061,3062543474945)⟩,⟨powerIntervalFromScaled (711484741984933409/1000000000000000000:ℚ) (6086275986033,6090617059019), powerIntervalFromScaled (737165393936351489/1000000000000000000:ℚ) (6409363624678,6413458792210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3045964530061,3062543474945), powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066)⟩,⟨powerIntervalFromScaled (709484081848676779/1000000000000000000:ℚ) (6061327185651,6065686240193), powerIntervalFromScaled (734803595800416351/1000000000000000000:ℚ) (6379431059565,6383550009775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662)⟩,⟨powerIntervalFromScaled (276844436386370491/500000000000000000:ℚ) (4221801522740,4227032291603), powerIntervalFromScaled (116314048331489509/200000000000000000:ℚ) (4535461897970,4540614013603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643)⟩,⟨powerIntervalFromScaled (353314159387320491/500000000000000000:ℚ) (6025770894278,6030155320811), powerIntervalFromScaled (146317958541549509/200000000000000000:ℚ) (6338771343190,6342922276295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318)⟩,⟨powerIntervalFromScaled (373029513253570491/500000000000000000:ℚ) (6522472652496,6526476147023), powerIntervalFromScaled (154415284284949509/200000000000000000:ℚ) (6856907840900,6860624000443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (34188269275583959/62500000000000000:ℚ) (4147747224673,4152991770518), powerIntervalFromScaled (574521884003227123/1000000000000000000:ℚ) (4455503082117,4460678294242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650)⟩,⟨powerIntervalFromScaled (43932601163096459/62500000000000000:ℚ) (5979718062434,5984134903257), powerIntervalFromScaled (727528590532527123/1000000000000000000:ℚ) (6287507775433,6291698498790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (46322641441208959/62500000000000000:ℚ) (6460118730473,6464173113060), powerIntervalFromScaled (766928990470027123/1000000000000000000:ℚ) (6790324776832,6794100045273)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (42791008153989127/62500000000000000:ℚ) (5754414895749,5758982905979), powerIntervalFromScaled (730314751726785881/1000000000000000000:ℚ) (6322662716125,6326826216900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (45014370032064127/62500000000000000:ℚ) (6195708222871,6199968698337), powerIntervalFromScaled (768533579459585881/1000000000000000000:ℚ) (6811058538493,6814815500600)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241)⟩,⟨powerIntervalFromScaled (504595263223431759/1000000000000000000:ℚ) (3687046103558,3692332312626), powerIntervalFromScaled (110976153831955327/200000000000000000:ℚ) (4235064940003,4240293043487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724)⟩,⟨powerIntervalFromScaled (672469670775131759/1000000000000000000:ℚ) (5605617787534,5610278723453), powerIntervalFromScaled (143380927805735327/200000000000000000:ℚ) (6154025285166,6158316790060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (704990569419931759/1000000000000000000:ℚ) (6005409448153,6009808268606), powerIntervalFromScaled (150494365972975327/200000000000000000:ℚ) (6604415614407,6608350934750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (120761543555418289/250000000000000000:ℚ) (3459627260103,3464904150526), powerIntervalFromScaled (532138299584729659/1000000000000000000:ℚ) (3984260177602,3989528367687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774)⟩,⟨powerIntervalFromScaled (164238249425693289/250000000000000000:ℚ) (5417943049955,5422713088260), powerIntervalFromScaled (700218835343029659/1000000000000000000:ℚ) (5946208233016,5950648340071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577)⟩,⟨powerIntervalFromScaled (60649959513965459/100000000000000000:ℚ) (4821825458230,4826878499294), powerIntervalFromScaled (687792011080274121/1000000000000000000:ℚ) (5792901928810,5797444998825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (318714656727812769/500000000000000000:ℚ) (5184679969310,5189572567979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (330449003579/2000000000000:ℚ) (723424156352,726157490051), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021)⟩,⟨powerIntervalFromScaled (23528507659814119/1000000000000000000:ℚ) (42132703588,42464906582), powerIntervalFromScaled (59661916772721793/200000000000000000:ℚ) (1712729825180,1717074814851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12612749418674,12626186433974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47192102297081793/200000000000000000:ℚ) (1216608783710,1220294329682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (8546996014361771/125000000000000000:ℚ) (199735631652,200861151875), powerIntervalFromScaled (3364490134099351/7812500000000000:ℚ) (2926163574231,2931331599488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27374934460738229/125000000000000000:ℚ) (1091174044448,1094650625241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12612749418674,12626186433974), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4193120219370577/15625000000000000:ℚ) (1467780109771,1471829835394)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (236525167534795661/1000000000000000000:ℚ) (1220857956847,1224550244499), powerIntervalFromScaled (444130615961602759/1000000000000000000:ℚ) (3060683189557,3065890921179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114920651160102759/1000000000000000000:ℚ) (425978835716,427913614928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747)⟩,⟨powerIntervalFromScaled (75321273591995661/1000000000000000000:ℚ) (230007642747,231256882165), powerIntervalFromScaled (295708456207102759/1000000000000000000:ℚ) (1690988642810,1695309576201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (324355727695456299/1000000000000000000:ℚ) (1935171858940,1939741020630), powerIntervalFromScaled (43784003316063311/100000000000000000:ℚ) (2997652450235,3002842657616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15463092704922,15494040666931)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10185544394643311/100000000000000000:ℚ) (357216201364,358929385903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747), powerIntervalFromScaled (649651937/503872000:ℚ) (17401469181871,17445745065009)⟩,⟨powerIntervalFromScaled (176986119655256299/1000000000000000000:ℚ) (799755421448,802661538412), powerIntervalFromScaled (29702588375423311/100000000000000000:ℚ) (1701989271450,1706322426765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (173738690594808537/500000000000000000:ℚ) (2139648253869,2144390897855), powerIntervalFromScaled (46536307027265211/100000000000000000:ℚ) (3276445035499,3281698866879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15463092704922,15494040666931), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943)⟩,⟨powerIntervalFromScaled (6924705011808537/500000000000000000:ℚ) (19448083533,19623196558), powerIntervalFromScaled (12258196025495211/100000000000000000:ℚ) (468029910849,470092132720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17401469181871,17445745065009), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (103843528859258537/500000000000000000:ℚ) (1009937492646,1013267804690), powerIntervalFromScaled (33260804110905211/100000000000000000:ℚ) (2007408867588,2012042703930)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (392311935434661121/1000000000000000000:ℚ) (2554018047766,2559028589841), powerIntervalFromScaled (456909398702797333/1000000000000000000:ℚ) (3189986530621,3195224417683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943), powerIntervalFromScaled (128886604519/102789888000:ℚ) (16375746599644,16412838014500)⟩,⟨powerIntervalFromScaled (51992348270161121/1000000000000000000:ℚ) (133943247518,134775331000), powerIntervalFromScaled (110721910259997333/1000000000000000000:ℚ) (403467541575,405331674213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18536605796951,18589157652620)⟩,⟨powerIntervalFromScaled (260545495624961121/1000000000000000000:ℚ) (1405854102521,1409820229754), powerIntervalFromScaled (328353874071997333/1000000000000000000:ℚ) (1970065851419,1974666729244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (403362448759359881/1000000000000000000:ℚ) (2659633685904,2664696380115), powerIntervalFromScaled (234600922391787959/500000000000000000:ℚ) (3315944742895,3321204762929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128886604519/102789888000:ℚ) (16375746599644,16412838014500), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504)⟩,⟨powerIntervalFromScaled (59689481916559881/1000000000000000000:ℚ) (163826081277,164796140898), powerIntervalFromScaled (59801307222037959/500000000000000000:ℚ) (451529298880,453542190118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18536605796951,18589157652620), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434)⟩,⟨powerIntervalFromScaled (275775401647259881/1000000000000000000:ℚ) (1527318527756,1531445083583), powerIntervalFromScaled (172479764918537959/500000000000000000:ℚ) (2117069850131,2121794768622)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (414076945654073317/1000000000000000000:ℚ) (2763313490391,2768421517423), powerIntervalFromScaled (481161203038760869/1000000000000000000:ℚ) (3439951711182,3445226805952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504), powerIntervalFromScaled (26223478529/20557977600:ℚ) (16999948558585,17041377864959)⟩,⟨powerIntervalFromScaled (67045597180573317/1000000000000000000:ℚ) (194092162562,195193914702), powerIntervalFromScaled (128144903059860869/1000000000000000000:ℚ) (499332718072,501486244385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19314976212525,19373389892789)⟩,⟨powerIntervalFromScaled (290781306640473317/1000000000000000000:ℚ) (1650046044797,1654320580752), powerIntervalFromScaled (361346105842860869/1000000000000000000:ℚ) (2265353271338,2270188440067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (424453095374774001/1000000000000000000:ℚ) (2864899464890,2870046486647), powerIntervalFromScaled (246392466910073523/500000000000000000:ℚ) (3561841479885,3567125133235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (16999948558585,17041377864959), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517)⟩,⟨powerIntervalFromScaled (74058397049474001/1000000000000000000:ℚ) (224403906110,225630700952), powerIntervalFromScaled (68173135830373523/500000000000000000:ℚ) (546626443120,548912607715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19314976212525,19373389892789), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (305561162443474001/1000000000000000000:ℚ) (1773799981332,1778210437821), powerIntervalFromScaled (188755681216973523/500000000000000000:ℚ) (2414689162982,2419621260675)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (434488616898884909/1000000000000000000:ℚ) (2964240591765,2969420740260), powerIntervalFromScaled (126017638056905251/250000000000000000:ℚ) (3681454677592,3686740904328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17636808969589,17682773252034)⟩,⟨powerIntervalFromScaled (80725633730784909/1000000000000000000:ℚ) (254472334863,255817316788), powerIntervalFromScaled (36051067508030251/250000000000000000:ℚ) (593182414534,595593384160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20110705569937,20175261670091)⟩,⟨powerIntervalFromScaled (320112967856884909/1000000000000000000:ℚ) (1898358194880,1902892914922), powerIntervalFromScaled (98363277959455251/250000000000000000:ℚ) (2564862443283,2569878624978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (111045319202179767/250000000000000000:ℚ) (3061192475984,3066400341556), powerIntervalFromScaled (128753906434911213/250000000000000000:ℚ) (3798638201849,3803921536031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17636808969589,17682773252034), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115)⟩,⟨powerIntervalFromScaled (21761276636779767/250000000000000000:ℚ) (284045925298,285502138990), powerIntervalFromScaled (37929124958461213/250000000000000000:ℚ) (638792478748,641320608495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20110705569937,20175261670091), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (83608691645479767/250000000000000000:ℚ) (2023511363025,2028159102076), powerIntervalFromScaled (102292303963211213/250000000000000000:ℚ) (2715668675872,2720756577652)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (226764443653286927/500000000000000000:ℚ) (3155617031463,3160847650410), powerIntervalFromScaled (525617771996042107/1000000000000000000:ℚ) (3913244939465,3918520422179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18286366332509,18337065450646)⟩,⟨powerIntervalFromScaled (46507329981436927/500000000000000000:ℚ) (312903084540,314463546530), powerIntervalFromScaled (158880612394242107/1000000000000000000:ℚ) (683265777526,685903626766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545)⟩,⟨powerIntervalFromScaled (174262322644586927/500000000000000000:ℚ) (2149061569725,2153811502430), powerIntervalFromScaled (424657583684142107/1000000000000000000:ℚ) (2866913035082,2872060776854)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (119030713588137467/250000000000000000:ℚ) (3387534449897,3392803969596), powerIntervalFromScaled (517512199997506491/1000000000000000000:ℚ) (3825529069278,3830811001559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18286366332509,18337065450646), powerIntervalFromScaled (272273331857/205579776000:ℚ) (18450744033501,18502658410866)⟩,⟨powerIntervalFromScaled (28056432933062467/250000000000000000:ℚ) (411485973256,413375472281), powerIntervalFromScaled (149054087698706491/1000000000000000000:ℚ) (622506428434,624993279875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545), powerIntervalFromScaled (144872381951/102789888000:ℚ) (21129866500457,21202501628875)⟩,⟨powerIntervalFromScaled (93993570451737467/250000000000000000:ℚ) (2400360936960,2405284323629), powerIntervalFromScaled (419038409499606491/1000000000000000000:ℚ) (2811743981891,2816871256680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (240330163301910057/500000000000000000:ℚ) (3434729442069,3440004033137), powerIntervalFromScaled (522428185679828603/1000000000000000000:ℚ) (3878653674867,3883932041687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (272273331857/205579776000:ℚ) (18450744033501,18502658410866), powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311)⟩,⟨powerIntervalFromScaled (57534975916310057/500000000000000000:ℚ) (426786352752,428723633780), powerIntervalFromScaled (152247835602928603/1000000000000000000:ℚ) (642058470963,644594806182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (21129866500457,21202501628875), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (191491099264110057/500000000000000000:ℚ) (2465903660512,2470865901079), powerIntervalFromScaled (426469698880028603/1000000000000000000:ℚ) (2884776124984,2889930165467)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395)⟩,⟨powerIntervalFromScaled (485110529313289831/1000000000000000000:ℚ) (3481215679529,3486494355329), powerIntervalFromScaled (527256942801001391/1000000000000000000:ℚ) (3931059379623,3936333205514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18781889593158,18836272647808)⟩,⟨powerIntervalFromScaled (117825704558789831/1000000000000000000:ℚ) (441777271865,443760601865), powerIntervalFromScaled (155353073942301391/1000000000000000000:ℚ) (661249953009,663834025663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21545175755200,21621168921165)⟩,⟨powerIntervalFromScaled (389931296821689831/1000000000000000000:ℚ) (2531441839326,2536440428120), powerIntervalFromScaled (433842701278001391/1000000000000000000:ℚ) (2957814701324,2962992853423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (489473203378675209/1000000000000000000:ℚ) (3526977896283,3532259722411), powerIntervalFromScaled (13299954810692987/25000000000000000:ℚ) (3982730049146,3987998415635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18781889593158,18836272647808), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105)⟩,⟨powerIntervalFromScaled (120492734655675209/1000000000000000000:ℚ) (456439556170,458467216589), powerIntervalFromScaled (3959238195792987/25000000000000000:ℚ) (680062006801,682692094681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21545175755200,21621168921165), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711)⟩,⟨powerIntervalFromScaled (396821350859875209/1000000000000000000:ℚ) (2596954326228,2601986812441), powerIntervalFromScaled (11028929332307987/25000000000000000:ℚ) (3030838321590,3036037990308)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581)⟩,⟨powerIntervalFromScaled (15429627880372537/31250000000000000:ℚ) (3572001160661,3577285254066), powerIntervalFromScaled (53665165828588169/100000000000000000:ℚ) (4033649876762,4038911921505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19116225929027,19173128821896)⟩,⟨powerIntervalFromScaled (1922981083050331/15625000000000000:ℚ) (470754941805,472825229084), powerIntervalFromScaled (16129692501738169/100000000000000000:ℚ) (698476528103,701150933130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21964864091918,22044288311922)⟩,⟨powerIntervalFromScaled (3153532321373603/7812500000000000:ℚ) (2662420445970,2667484433600), powerIntervalFromScaled (44841287401998169/100000000000000000:ℚ) (3103826038825,3109044688147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (248967470745367077/500000000000000000:ℚ) (3616270869765,3621556397859), powerIntervalFromScaled (135304266677166017/250000000000000000:ℚ) (4083803378212,4089058294116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19116225929027,19173128821896), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826)⟩,⟨powerIntervalFromScaled (62779809064017077/500000000000000000:ℚ) (484706027324,486817253235), powerIntervalFromScaled (41033748956016017/250000000000000000:ℚ) (716476142390,719193190490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21964864091918,22044288311922), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (205211717208567077/500000000000000000:ℚ) (2727819975654,2732913123406), powerIntervalFromScaled (113902391251541017/250000000000000000:ℚ) (3176757331111,3181992483868)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318)⟩,⟨powerIntervalFromScaled (62754187439141471/125000000000000000:ℚ) (3659772744246,3665058924000), powerIntervalFromScaled (545694146586735531/1000000000000000000:ℚ) (4133175386641,4138422420970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19453757693110,19513231922512)⟩,⟨powerIntervalFromScaled (15994871629803971/125000000000000000:ℚ) (498276230861,500426722704), powerIntervalFromScaled (166883473106135531/1000000000000000000:ℚ) (734044174327,736802215226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22388938491820,22471867293402)⟩,⟨powerIntervalFromScaled (52141877962603971/125000000000000000:ℚ) (2793133126494,2798253147661), powerIntervalFromScaled (462747010195135531/1000000000000000000:ℚ) (3249612085369,3254861323080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (126510879187976909/250000000000000000:ℚ) (3702492823364,3707778920401), powerIntervalFromScaled (550082629319126737/1000000000000000000:ℚ) (4181751047858,4186989501332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19453757693110,19513231922512), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558)⟩,⟨powerIntervalFromScaled (32567152074726909/250000000000000000:ℚ) (511449751931,513637852600), powerIntervalFromScaled (169542092199326737/1000000000000000000:ℚ) (751164620189,753962027116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22388938491820,22471867293402), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399)⟩,⟨powerIntervalFromScaled (105946672042476909/250000000000000000:ℚ) (2858340526834,2863485189139), powerIntervalFromScaled (469824975883426737/1000000000000000000:ℚ) (3322370582228,3327631544916)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500)⟩,⟨powerIntervalFromScaled (254982373005418249/500000000000000000:ℚ) (3744417460340,3749702788007), powerIntervalFromScaled (554382248767190491/1000000000000000000:ℚ) (4229515815866,4234745041753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19794489506757,19856586906565)⟩,⟨powerIntervalFromScaled (66244140213318249/500000000000000000:ℚ) (524211537301,526435605225), powerIntervalFromScaled (172110590873690491/1000000000000000000:ℚ) (767822122889,770657292204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22817405885855,22903913304576)⟩,⟨powerIntervalFromScaled (215189106575268249/500000000000000000:ℚ) (2923423206285,2928590331700), powerIntervalFromScaled (476843230674790491/1000000000000000000:ℚ) (3395013481864,3400283867852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (32112308896398183/62500000000000000:ℚ) (3785533317969,3790817236408), powerIntervalFromScaled (13964818530176873/25000000000000000:ℚ) (4276455448624,4281674851815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19794489506757,19856586906565), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151)⟩,⟨powerIntervalFromScaled (8413609260129433/62500000000000000:ℚ) (536547250437,538805659428), powerIntervalFromScaled (4364717732191873/25000000000000000:ℚ) (784001949341,786873300100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22817405885855,22903913304576), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (27306836629491933/62500000000000000:ℚ) (2988362580913,2993550045454), powerIntervalFromScaled (12095038635854373/25000000000000000:ℚ) (3467521810705,3472799376386)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384)⟩,⟨powerIntervalFromScaled (64692482875745447/125000000000000000:ℚ) (3825827364484,3831109279688), powerIntervalFromScaled (281356922643439859/500000000000000000:ℚ) (4322556004070,4327765040150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20138425961117,20203198698959)⟩,⟨powerIntervalFromScaled (17082096553320447/125000000000000000:ℚ) (548443244113,550734383119), powerIntervalFromScaled (88488094972189859/500000000000000000:ℚ) (799689969944,802595943395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978)⟩,⟨powerIntervalFromScaled (55422499553070447/125000000000000000:ℚ) (3053140439361,3058346172862), powerIntervalFromScaled (245349846623139859/500000000000000000:ℚ) (3539876948979,3545159508572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (260596633714197933/500000000000000000:ℚ) (3865286869666,3870566232531), powerIntervalFromScaled (566745301981710239/1000000000000000000:ℚ) (4367803836333,4373002010637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20138425961117,20203198698959), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679)⟩,⟨powerIntervalFromScaled (69302558141897933/500000000000000000:ℚ) (559886535851,562208808624), powerIntervalFromScaled (179272777648310239/1000000000000000000:ℚ) (814872639948,817811698971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (224894917861697933/500000000000000000:ℚ) (3117738929868,3122960915730), powerIntervalFromScaled (497537449372210239/1000000000000000000:ℚ) (3612060618998,3617346044283)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950)⟩,⟨powerIntervalFromScaled (3279730732274563/6250000000000000:ℚ) (3903899401171,3909175706532), powerIntervalFromScaled (142671713638153127/250000000000000000:ℚ) (4412185592187,4417372458856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20485571617564,20553072193052)⟩,⟨powerIntervalFromScaled (877890905623313/6250000000000000:ℚ) (570864785862,573216610556), powerIntervalFromScaled (45369554865703127/250000000000000000:ℚ) (829536982528,832507611032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517)⟩,⟨powerIntervalFromScaled (2850866859178313/6250000000000000:ℚ) (3182140548076,3187376823003), powerIntervalFromScaled (126078647802328127/250000000000000000:ℚ) (3684054874152,3689341094187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (13205764396426059/25000000000000000:ℚ) (3941652821086,3946925606748), powerIntervalFromScaled (287269124252567961/500000000000000000:ℚ) (4455688207694,4460863368710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20485571617564,20553072193052), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894)⟩,⟨powerIntervalFromScaled (3555720637641059/25000000000000000:ℚ) (581366277257,583746085957), powerIntervalFromScaled (91796132335317961/500000000000000000:ℚ) (843670573445,846671275707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11560659427728559/25000000000000000:ℚ) (3246328125593,3251576779303), powerIntervalFromScaled (255515449125767961/500000000000000000:ℚ) (3755842088544,3761127089373)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264)⟩,⟨powerIntervalFromScaled (53161400920445571/100000000000000000:ℚ) (3978535282671,3983804128435), powerIntervalFromScaled (289149615774617129/500000000000000000:ℚ) (4498298905035,4503462009257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20835931008131,20906212251103)⟩,⟨powerIntervalFromScaled (14390372736095571/100000000000000000:ℚ) (591379898286,593786136480), powerIntervalFromScaled (92807332366567129/500000000000000000:ℚ) (857261527094,860290827060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279)⟩,⟨powerIntervalFromScaled (46865267200725571/100000000000000000:ℚ) (3310284819230,3315543994156), powerIntervalFromScaled (258843076025367129/500000000000000000:ℚ) (3827404947225,3832686771562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760)⟩,⟨powerIntervalFromScaled (534906984919990071/1000000000000000000:ℚ) (4014535227324,4019799753997), powerIntervalFromScaled (72746194195069777/125000000000000000:ℚ) (4540005189530,4545155931716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20835931008131,20906212251103), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673)⟩,⟨powerIntervalFromScaled (145487021717290071/1000000000000000000:ℚ) (600895126425,603326252415), powerIntervalFromScaled (23443146656482277/125000000000000000:ℚ) (870298483870,873354924415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (474817381403390071/1000000000000000000:ℚ) (3373994100889,3379261991859), powerIntervalFromScaled (65535017022332277/125000000000000000:ℚ) (3898726436973,3904003183881)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (521789536221693181/1000000000000000000:ℚ) (3871739095502,3877017985843), powerIntervalFromScaled (605234630152562883/1000000000000000000:ℚ) (4807162478937,4812221198728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444)⟩,⟨powerIntervalFromScaled (130658745306893181/1000000000000000000:ℚ) (513685634684,515880069678), powerIntervalFromScaled (207326946104762883/1000000000000000000:ℚ) (1007384085826,1010709651821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (464600569905293181/1000000000000000000:ℚ) (3268616899436,3273869423399), powerIntervalFromScaled (553480845154462883/1000000000000000000:ℚ) (4219487933737,4224719161411)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017)⟩,⟨powerIntervalFromScaled (527575159721428271/1000000000000000000:ℚ) (3934520696008,3939794186516), powerIntervalFromScaled (153071542941107311/250000000000000000:ℚ) (4889079904627,4894106082124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617)⟩,⟨powerIntervalFromScaled (133019288262228271/1000000000000000000:ℚ) (527279142213,529511788631), powerIntervalFromScaled (52722576506107311/250000000000000000:ℚ) (1032739635244,1036111920872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (476274303245228271/1000000000000000000:ℚ) (3389106379534,3394376083274), powerIntervalFromScaled (141646496343257311/250000000000000000:ℚ) (4366012905254,4371211522308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (532994216700056541/1000000000000000000:ℚ) (3993611771741,3998878865380), powerIntervalFromScaled (309485687980370263/500000000000000000:ℚ) (4967142335634,4972135668534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995)⟩,⟨powerIntervalFromScaled (135008720865356541/1000000000000000000:ℚ) (538821885679,541086582092), powerIntervalFromScaled (107041239749320263/500000000000000000:ℚ) (1055621551516,1059035229490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (487697457444756541/1000000000000000000:ℚ) (3508328554137,3513609199987), powerIntervalFromScaled (289721509432520263/500000000000000000:ℚ) (4511282904640,4516442219578)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898)⟩,⟨powerIntervalFromScaled (538044948307698077/1000000000000000000:ℚ) (4048935258491,4054195224907), powerIntervalFromScaled (625288330467553797/1000000000000000000:ℚ) (5041261059195,5046221576661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183)⟩,⟨powerIntervalFromScaled (136625311540198077/1000000000000000000:ℚ) (548259073990,550549709132), powerIntervalFromScaled (216901582796053797/1000000000000000000:ℚ) (1075959884298,1079409753943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (498868519959098077/1000000000000000000:ℚ) (3626165429086,3631451171097), powerIntervalFromScaled (592050295616153797/1000000000000000000:ℚ) (4655174259660,4660288023836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (54272562383692663/100000000000000000:ℚ) (4100418485285,4105670843969), powerIntervalFromScaled (315617576879558497/500000000000000000:ℚ) (5111351567417,5116279613627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982)⟩,⟨powerIntervalFromScaled (13786735649242663/100000000000000000:ℚ) (555544680574,557855180483), powerIntervalFromScaled (109672881280308497/500000000000000000:ℚ) (1093691808563,1097172780194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (50978600430592663/100000000000000000:ℚ) (3742503179231,3747788556770), powerIntervalFromScaled (302203097096408497/500000000000000000:ℚ) (4797567186793,4802629587943)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170)⟩,⟨powerIntervalFromScaled (273517269909006227/500000000000000000:ℚ) (4147993123717,4153237626937), powerIntervalFromScaled (318404997029198209/500000000000000000:ℚ) (5177333504123,5182229721575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780)⟩,⟨powerIntervalFromScaled (69366589405706227/500000000000000000:ℚ) (560641289924,562965604243), powerIntervalFromScaled (110706597409698209/500000000000000000:ℚ) (1108761483431,1112268562101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (260224224598456227/500000000000000000:ℚ) (3857231945574,3862511876629), powerIntervalFromScaled (308254560389548209/500000000000000000:ℚ) (4938345616008,4943351271521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402)⟩,⟨powerIntervalFromScaled (137742504788954879/250000000000000000:ℚ) (4191595145941,4196831761437), powerIntervalFromScaled (642011028386148127/1000000000000000000:ℚ) (5239130619234,5243995931826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935)⟩,⟨powerIntervalFromScaled (34805281903804879/250000000000000000:ℚ) (563520011114,565852098715), powerIntervalFromScaled (223102084039448127/1000000000000000000:ℚ) (1121119947837,1124648216528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (132713604427604879/250000000000000000:ℚ) (3970245652972,3975515427191), powerIntervalFromScaled (628357508262548127/1000000000000000000:ℚ) (5077397032207,5082340982185)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (258236123356937231/500000000000000000:ℚ) (3814320373400,3819602923121), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (50635706820437231/500000000000000000:ℚ) (354232325206,355935486414), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (251472166454737231/500000000000000000:ℚ) (3669462472904,3674748696385), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T26Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T26Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T26Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T26Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T26Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T26Pack4Fast.wy smallRowParametersB8T26Pack4Fast.wz smallRowParametersB8T26Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T27Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7633753273129/8000000000000:ℚ),(5247217273129/8000000000000:ℚ),(-98767/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (97322872952674271/125000000000000000:ℚ) (6941363274054,6945003125262), powerIntervalFromScaled (29844122824894279/31250000000000000:ℚ) (9350579357655,9351480956752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354)⟩,⟨powerIntervalFromScaled (102266154149086771/125000000000000000:ℚ) (7461599969489,7464737917122), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621)⟩,⟨powerIntervalFromScaled (93706609983249271/125000000000000000:ℚ) (6568355377513,6572320879726), powerIntervalFromScaled (3631268828135613/3906250000000000:ℚ) (8989930480387,8991305111760)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354), powerIntervalFromScaled (310303069/1027898880:ℚ) (725838724964,734584530206)⟩,⟨powerIntervalFromScaled (184263070842678207/200000000000000000:ℚ) (8873232172539,8874755463358), powerIntervalFromScaled (958975214811157037/1000000000000000000:ℚ) (9407238299433,9408063750746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639)⟩,⟨powerIntervalFromScaled (169338012374018207/200000000000000000:ℚ) (7844595343439,7847330313990), powerIntervalFromScaled (890930720732957037/1000000000000000000:ℚ) (8449608067801,8451652287820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (877677131847833409/1000000000000000000:ℚ) (8266878674703,8269138279817), powerIntervalFromScaled (921298773459216351/1000000000000000000:ℚ) (8872999231156,8874522816522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (725838724964,734584530206), powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773)⟩,⟨powerIntervalFromScaled (930204004302133409/1000000000000000000:ℚ) (8998384304526,8999748082028), powerIntervalFromScaled (966816176310116351/1000000000000000000:ℚ) (9519648880699,9520321810154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227)⟩,⟨powerIntervalFromScaled (849350747156733409/1000000000000000000:ℚ) (7880580462533,7883276171281), powerIntervalFromScaled (892608052012916351/1000000000000000000:ℚ) (8472823112790,8474839560647)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068)⟩,⟨powerIntervalFromScaled (467705470516070491/500000000000000000:ℚ) (9071953484247,9073222326526), powerIntervalFromScaled (971030026814527123/1000000000000000000:ℚ) (9580233217530,9580823153628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227), powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356)⟩,⟨powerIntervalFromScaled (424127524201670491/500000000000000000:ℚ) (7865755132170,7868467044804), powerIntervalFromScaled (890574634782727123/1000000000000000000:ℚ) (8444682250735,8446732351754)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141)⟩,⟨powerIntervalFromScaled (55125562913364127/62500000000000000:ℚ) (8326464672513,8328654673330), powerIntervalFromScaled (904503346111428227/1000000000000000000:ℚ) (8638032755242,8639848942720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1100619649327,1111765895631)⟩,⟨powerIntervalFromScaled (59095067354051627/62500000000000000:ℚ) (9215336991052,9216418355804), powerIntervalFromScaled (963952090317928227/1000000000000000000:ℚ) (9478539743367,9479268672819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356), powerIntervalFromScaled (24648527087/51394944000:ℚ) (2000352621689,2015105804441)⟩,⟨powerIntervalFromScaled (53449192923989127/62500000000000000:ℚ) (7959696658667,7962305219942), powerIntervalFromScaled (877170347247028227/1000000000000000000:ℚ) (8259916526051,8262184223765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (438930015145058089/500000000000000000:ℚ) (8269391765445,8271648447349), powerIntervalFromScaled (900233908029885881/1000000000000000000:ℚ) (8578620616772,8580509347592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1100619649327,1111765895631), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (472637455009408089/500000000000000000:ℚ) (9211837413109,9212923391941), powerIntervalFromScaled (963468073405385881/1000000000000000000:ℚ) (9471598022813,9472336383268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (2000352621689,2015105804441), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756)⟩,⟨powerIntervalFromScaled (425872781725158089/500000000000000000:ℚ) (7913014020036,7915674139959), powerIntervalFromScaled (873494776169185881/1000000000000000000:ℚ) (8209477201228,8211803276348)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (16379004919/34263296000:ℚ) (1986158218587,2000871774988)⟩,⟨powerIntervalFromScaled (872686815948731759/1000000000000000000:ℚ) (8198402713821,8200741546904), powerIntervalFromScaled (27967096102448533/31250000000000000:ℚ) (8505229702043,8507207229392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1274435548071,1286480427721)⟩,⟨powerIntervalFromScaled (944125950675431759/1000000000000000000:ℚ) (9195509062945,9196616544960), powerIntervalFromScaled (15032638891763329/15625000000000000:ℚ) (9451826677405,9452591859155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2238544084927,2253895855566)⟩,⟨powerIntervalFromScaled (847384407890931759/1000000000000000000:ℚ) (7853981208962,7856705961783), powerIntervalFromScaled (13576652230607079/15625000000000000:ℚ) (8146639120457,8149037300924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (1986158218587,2000871774988), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (433246420259095133/500000000000000000:ℚ) (8113659980264,8116095725756), powerIntervalFromScaled (177729352410355327/200000000000000000:ℚ) (8418029243813,8420111094686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1274435548071,1286480427721), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190)⟩,⟨powerIntervalFromScaled (471039103460695133/500000000000000000:ℚ) (9166430302144,9167575975650), powerIntervalFromScaled (191963805820675327/200000000000000000:ℚ) (9419315322351,9420124479167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2238544084927,2253895855566), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794)⟩,⟨powerIntervalFromScaled (421054011230495133/500000000000000000:ℚ) (7782745926008,7785547823962), powerIntervalFromScaled (172681635083555327/200000000000000000:ℚ) (8071560619988,8074044039453)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2258219165379,2273615015054)⟩,⟨powerIntervalFromScaled (214820490818693289/250000000000000000:ℚ) (8015354082271,8017900659681), powerIntervalFromScaled (881337326450230887/1000000000000000000:ℚ) (8317216734709,8319417578540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1462180690852,1475074057584)⟩,⟨powerIntervalFromScaled (234784014755443289/250000000000000000:ℚ) (9124701392136,9125901640367), powerIntervalFromScaled (956663418924730887/1000000000000000000:ℚ) (9374175884017,9375045829798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794), powerIntervalFromScaled (5449426967/10278988800:ℚ) (2491362778581,2507223023920)⟩,⟨powerIntervalFromScaled (208980290597043289/250000000000000000:ℚ) (7699478994026,7702369880796), powerIntervalFromScaled (857007413445330887/1000000000000000000:ℚ) (7984423419639,7987004512201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2258219165379,2273615015054), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (425529231233552969/500000000000000000:ℚ) (7903704165867,7906374520890), powerIntervalFromScaled (873023616675629659/1000000000000000000:ℚ) (8203018576894,8205352095045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1462180690852,1475074057584), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (467652148570952969/500000000000000000:ℚ) (9070444816456,9071715614169), powerIntervalFromScaled (952627464128329659/1000000000000000000:ℚ) (9316543033833,9317490140134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5449426967/10278988800:ℚ) (2491362778581,2507223023920), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796)⟩,⟨powerIntervalFromScaled (414414487122202969/500000000000000000:ℚ) (7604374802046,7607365747310), powerIntervalFromScaled (849709255355429659/1000000000000000000:ℚ) (7885433156372,7888123552498)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2702140383480,2718334199885)⟩,⟨powerIntervalFromScaled (82652519960885459/100000000000000000:ℚ) (7573561934812,7576584933185), powerIntervalFromScaled (868202122098575853/1000000000000000000:ℚ) (8137017807531,8139426967012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740)⟩,⟨powerIntervalFromScaled (91992554492335459/100000000000000000:ℚ) (8853713555393,8855261496479), powerIntervalFromScaled (952208201851875853/1000000000000000000:ℚ) (9310562440586,9311517524652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796), powerIntervalFromScaled (14598045323/25697472000:ℚ) (2898313972255,2914750513136)⟩,⟨powerIntervalFromScaled (80688356828375459/100000000000000000:ℚ) (7312461031276,7315748347600), powerIntervalFromScaled (846011111868575853/1000000000000000000:ℚ) (7835421008116,7838165950552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2702140383480,2718334199885), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (804096216802392109/1000000000000000000:ℚ) (7275642148245,7278965672008), powerIntervalFromScaled (845606728587374121/1000000000000000000:ℚ) (7829958369517,7832709242157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (907149039790592109/1000000000000000000:ℚ) (8674914033255,8676684892921), powerIntervalFromScaled (938792849701674121/1000000000000000000:ℚ) (9119837505568,9121044097199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/25697472000:ℚ) (2898313972255,2914750513136), powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641)⟩,⟨powerIntervalFromScaled (787481423798792109/1000000000000000000:ℚ) (7057390253935,7060922870640), powerIntervalFromScaled (825989369709874121/1000000000000000000:ℚ) (7566400878912,7569431300854)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (404430670959762769/500000000000000000:ℚ) (7338621401172,7341882829885)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (216916541691/400000000000:ℚ) (4095633306172,4100886411267), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (1696007410121/5000000000000:ℚ) (2065719664571,2070402975499), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (215413036573114119/1000000000000000000:ℚ) (1065205604574,1068636406755), powerIntervalFromScaled (99072663738750729/125000000000000000:ℚ) (7124159854280,7127629517731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (73614295592513229/125000000000000000:ℚ) (4619250149428,4624375891698)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (317845356701602759/1000000000000000000:ℚ) (1878773941578,1883289922364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (177798607233697241/1000000000000000000:ℚ) (805116621290,808034467550), powerIntervalFromScaled (283087134759641463/500000000000000000:ℚ) (4361385740037,4366585496127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152017455325741463/500000000000000000:ℚ) (1760890611786,1765287484996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516889062078497333/1000000000000000000:ℚ) (3818811599239,3824093907228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (75729232319102667/1000000000000000000:ℚ) (231827134589,233083619030), powerIntervalFromScaled (266980381744339943/500000000000000000:ℚ) (4004180370074,4009446186739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249458115616197333/1000000000000000000:ℚ) (1319444262741,1323287142698)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429)⟩,⟨powerIntervalFromScaled (12245698890985683/62500000000000000:ℚ) (927642037195,930814575091), powerIntervalFromScaled (510387930604401391/1000000000000000000:ℚ) (3748950893537,3754236097492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (134242928099898609/1000000000000000000:ℚ) (534369432678,536621808854), powerIntervalFromScaled (24530427512814317/62500000000000000:ℚ) (2555679198815,2560690609053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206731152653301391/1000000000000000000:ℚ) (1003164020256,1006481721939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (259866427265393181/1000000000000000000:ℚ) (1400512384098,1404471118817), powerIntervalFromScaled (297920056212339859/500000000000000000:ℚ) (4698705655870,4703804372495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (51588255247710141/500000000000000000:ℚ) (363994633225,365730454652), powerIntervalFromScaled (379931911043806819/1000000000000000000:ℚ) (2437307106370,2442252706597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (126850991149239859/500000000000000000:ℚ) (1352315186169,1356205881362)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287)⟩,⟨powerIntervalFromScaled (391689605897256541/1000000000000000000:ℚ) (2548110253042,2553117694954), powerIntervalFromScaled (143377418097857311/250000000000000000:ℚ) (4444057008665,4449235359360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761)⟩,⟨powerIntervalFromScaled (38398744190292689/250000000000000000:ℚ) (650362450394,652919541093), powerIntervalFromScaled (301812369321643459/1000000000000000000:ℚ) (1742144998022,1746521904569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069)⟩,⟨powerIntervalFromScaled (52383474868256541/1000000000000000000:ℚ) (135415617805,136254708994), powerIntervalFromScaled (52819679167407311/250000000000000000:ℚ) (1035515378767,1038892724139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (42476697310122663/100000000000000000:ℚ) (2867990361293,2873138487461), powerIntervalFromScaled (612397607199553797/1000000000000000000:ℚ) (4890377934691,4895403580592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (143394540970646203/1000000000000000000:ℚ) (588329973664,590728188071), powerIntervalFromScaled (29646288058617337/100000000000000000:ℚ) (1697285403999,1701613345767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400)⟩,⟨powerIntervalFromScaled (6560069497232663/100000000000000000:ℚ) (188020797306,189096714786), powerIntervalFromScaled (229502441417753797/1000000000000000000:ℚ) (1168343319209,1171950771243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490)⟩,⟨powerIntervalFromScaled (114339361718604879/250000000000000000:ℚ) (3194550594794,3199789406891), powerIntervalFromScaled (325415339595198209/500000000000000000:ℚ) (5344448380834,5349258619711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (67125218676101791/500000000000000000:ℚ) (534413036352,536665533441), powerIntervalFromScaled (73046709161545121/250000000000000000:ℚ) (1661693233578,1665981115567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711)⟩,⟨powerIntervalFromScaled (19442663440579879/250000000000000000:ℚ) (240999218899,242291915398), powerIntervalFromScaled (123348754506248209/500000000000000000:ℚ) (1298198974347,1302010325409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (244726118127837231/500000000000000000:ℚ) (3526757512811,3532039325820), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (144497439133562769/500000000000000000:ℚ) (1635279708669,1639537154474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (44441160237937231/500000000000000000:ℚ) (292833397649,294321785274), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T27Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T27Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (112336148147860057/500000000000000000:ℚ) (1132648560451,1136196419583), powerIntervalFromScaled (744173710116702759/1000000000000000000:ℚ) (6498443301322,6502466508333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (143004119000610057/500000000000000000:ℚ) (1610686065064,1614914620510), powerIntervalFromScaled (764514982534702759/1000000000000000000:ℚ) (6759169552081,6762972157349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (169925963268710057/500000000000000000:ℚ) (2071500431014,2076188516724), powerIntervalFromScaled (815017819392702759/1000000000000000000:ℚ) (7420242000393,7423421801875)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (65819066198861771/125000000000000000:ℚ) (3923400728515,3928675280930), powerIntervalFromScaled (322083584000115701/500000000000000000:ℚ) (5264816735246,5269668893665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766)⟩,⟨powerIntervalFromScaled (75189470556436771/125000000000000000:ℚ) (4764136278726,4769211290544), powerIntervalFromScaled (352707464455615701/500000000000000000:ℚ) (6010683250018,6015078351805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969)⟩,⟨powerIntervalFromScaled (81646782878899271/125000000000000000:ℚ) (5372544367838,5377339408775), powerIntervalFromScaled (379560975375515701/500000000000000000:ℚ) (6689730014598,6693592806129)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766), powerIntervalFromScaled (2455702391/4282912000:ℚ) (2957849784739,2974347786525)⟩,⟨powerIntervalFromScaled (128850277631427449/200000000000000000:ℚ) (5265820852356,5270672492897), powerIntervalFromScaled (43447491853436151/62500000000000000:ℚ) (5883645244095,5888128062875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2457540248862,2473339545814)⟩,⟨powerIntervalFromScaled (138870442445647449/200000000000000000:ℚ) (5873676422244,5878165958824), powerIntervalFromScaled (46670460086754901/62500000000000000:ℚ) (6530997626041,6534994096556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (140281061912146751/250000000000000000:ℚ) (4304755625221,4309968748324), powerIntervalFromScaled (9656506386501827/15625000000000000:ℚ) (4955967493858,4960965637192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (2957849784739,2974347786525), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (162780174501371751/250000000000000000:ℚ) (5347922750715,5352731121666), powerIntervalFromScaled (21883941783469279/31250000000000000:ℚ) (5947041938657,5951481470142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2457540248862,2473339545814), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133)⟩,⟨powerIntervalFromScaled (174837188407746751/250000000000000000:ℚ) (5935433334856,5939880865536), powerIntervalFromScaled (2930926135385613/3906250000000000:ℚ) (6576846423942,6580804844787)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530)⟩,⟨powerIntervalFromScaled (114351192136198207/200000000000000000:ℚ) (4424247995617,4429431677979), powerIntervalFromScaled (150287134673580681/250000000000000000:ℚ) (4759894186546,4764970774523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3273675830168,3290410792368)⟩,⟨powerIntervalFromScaled (133146545599438207/200000000000000000:ℚ) (5523887429719,5528597005036), powerIntervalFromScaled (172784458031105681/250000000000000000:ℚ) (5834054430850,5838570427519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133), powerIntervalFromScaled (57501384487/102789888000:ℚ) (2802361255783,2818686924794)⟩,⟨powerIntervalFromScaled (142581022950918207/200000000000000000:ℚ) (6104007987235,6108336190841), powerIntervalFromScaled (184828929203555681/250000000000000000:ℚ) (6436654318980,6440727628093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (568543238496619711/1000000000000000000:ℚ) (4388031041440,4393224142129), powerIntervalFromScaled (597555254511957037/1000000000000000000:ℚ) (4718448318177,4723540019198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3273675830168,3290410792368), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295)⟩,⟨powerIntervalFromScaled (666589727670919711/1000000000000000000:ℚ) (5534263296159,5538966792228), powerIntervalFromScaled (691539360451457037/1000000000000000000:ℚ) (5838999250831,5843511966319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57501384487/102789888000:ℚ) (2802361255783,2818686924794), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566)⟩,⟨powerIntervalFromScaled (712626341343819711/1000000000000000000:ℚ) (6100526487373,6104857223590), powerIntervalFromScaled (738670817889957037/1000000000000000000:ℚ) (6428465795179,6432545680336)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3493929673519,3510746589675)⟩,⟨powerIntervalFromScaled (666664430511933409/1000000000000000000:ℚ) (5535168028485,5539870993145), powerIntervalFromScaled (691160909475851489/1000000000000000000:ℚ) (5834338592670,5838854400944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3045964530061,3062543474945)⟩,⟨powerIntervalFromScaled (711484741984933409/1000000000000000000:ℚ) (6086275986033,6090617059019), powerIntervalFromScaled (737165393936351489/1000000000000000000:ℚ) (6409363624678,6413458792210)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3493929673519,3510746589675), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (665961018257476779/1000000000000000000:ℚ) (5526650787228,5531358746217), powerIntervalFromScaled (690007081454616351/1000000000000000000:ℚ) (5820136321494,5824661521351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3045964530061,3062543474945), powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066)⟩,⟨powerIntervalFromScaled (709484081848676779/1000000000000000000:ℚ) (6061327185651,6065686240193), powerIntervalFromScaled (734803595800416351/1000000000000000000:ℚ) (6379431059565,6383550009775)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662)⟩,⟨powerIntervalFromScaled (276844436386370491/500000000000000000:ℚ) (4221801522740,4227032291603), powerIntervalFromScaled (116314048331489509/200000000000000000:ℚ) (4535461897970,4540614013603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3721997552537,3738832505305)⟩,⟨powerIntervalFromScaled (332241928654220491/500000000000000000:ℚ) (5508778070453,5513496448354), powerIntervalFromScaled (137616537655109509/200000000000000000:ℚ) (5796473528104,5801014265022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643)⟩,⟨powerIntervalFromScaled (353314159387320491/500000000000000000:ℚ) (6025770894278,6030155320811), powerIntervalFromScaled (146317958541549509/200000000000000000:ℚ) (6338771343190,6342922276295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (34188269275583959/62500000000000000:ℚ) (4147747224673,4152991770518), powerIntervalFromScaled (574521884003227123/1000000000000000000:ℚ) (4455503082117,4460678294242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3721997552537,3738832505305), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (41389844648440209/62500000000000000:ℚ) (5481633657520,5486367700017), powerIntervalFromScaled (685392770068427123/1000000000000000000:ℚ) (5763448509112,5768010698500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650)⟩,⟨powerIntervalFromScaled (43932601163096459/62500000000000000:ℚ) (5979718062434,5984134903257), powerIntervalFromScaled (727528590532527123/1000000000000000000:ℚ) (6287507775433,6291698498790)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5156552998831,5172171451119)⟩,⟨powerIntervalFromScaled (33717532632251627/62500000000000000:ℚ) (4064703526292,4069961261910), powerIntervalFromScaled (566621626427928227/1000000000000000000:ℚ) (4366413538171,4371612056273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3957922457709,3974708928161)⟩,⟨powerIntervalFromScaled (41201673400739127/62500000000000000:ℚ) (5445318608002,5450073305485), powerIntervalFromScaled (681942616671028227/1000000000000000000:ℚ) (5721176803750,5725766055633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3566463123076,3583292943775)⟩,⟨powerIntervalFromScaled (43648023303151627/62500000000000000:ℚ) (5923299883674,5927755740387), powerIntervalFromScaled (722624852942128227/1000000000000000000:ℚ) (6225783842730,6230021679377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5156552998831,5172171451119), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (265549132680058089/500000000000000000:ℚ) (3972906236467,3978175715400), powerIntervalFromScaled (557874738454985881/1000000000000000000:ℚ) (4268439455872,4273660589105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3957922457709,3974708928161), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (327728330654408089/500000000000000000:ℚ) (5399951318030,5404731330570), powerIntervalFromScaled (677737792567185881/1000000000000000000:ℚ) (5669791291138,5674412836321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3566463123076,3583292943775), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (346486609530908089/500000000000000000:ℚ) (5856667962199,5861168904387), powerIntervalFromScaled (716883726030485881/1000000000000000000:ℚ) (6153763417482,6158055116038)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5493988612728,5509034372568)⟩,⟨powerIntervalFromScaled (521870556190731759/1000000000000000000:ℚ) (3872616073874,3877894898799), powerIntervalFromScaled (8566981208919579/15625000000000000:ℚ) (4161851598420,4167093665611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4201746399367,4218415315068)⟩,⟨powerIntervalFromScaled (650932461940731759/1000000000000000000:ℚ) (5345667637828,5350477221565), powerIntervalFromScaled (2628063148808801/3906250000000000:ℚ) (5609442353640,5614100971403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3843511042957,3860329287833)⟩,⟨powerIntervalFromScaled (686741064664231759/1000000000000000000:ℚ) (5779994552321,5784546027538), powerIntervalFromScaled (22197208351242283/31250000000000000:ℚ) (6071631033398,6075982679389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5493988612728,5509034372568), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241)⟩,⟨powerIntervalFromScaled (255901353658145133/500000000000000000:ℚ) (3764119433188,3769404166035), powerIntervalFromScaled (107572744527535327/200000000000000000:ℚ) (4046946055695,4052206297275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4201746399367,4218415315068), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (322829877173445133/500000000000000000:ℚ) (5282621055900,5287463990919), powerIntervalFromScaled (133417588794755327/200000000000000000:ℚ) (5540298114390,5544998061798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3843511042957,3860329287833), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724)⟩,⟨powerIntervalFromScaled (339838557433995133/500000000000000000:ℚ) (5693472876527,5698079621644), powerIntervalFromScaled (140582295922955327/200000000000000000:ℚ) (5979592245848,5984009174532)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (120761543555418289/250000000000000000:ℚ) (3459627260103,3464904150526), powerIntervalFromScaled (532138299584729659/1000000000000000000:ℚ) (3984260177602,3989528367687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (156692360670818289/250000000000000000:ℚ) (5058689287149,5063641860434), powerIntervalFromScaled (666182195100829659/1000000000000000000:ℚ) (5529328454284,5534034845175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774)⟩,⟨powerIntervalFromScaled (164238249425693289/250000000000000000:ℚ) (5417943049955,5422713088260), powerIntervalFromScaled (700218835343029659/1000000000000000000:ℚ) (5946208233016,5950648340071)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (58499881850635459/100000000000000000:ℚ) (4574518105898,4579658202120), powerIntervalFromScaled (657582504791374121/1000000000000000000:ℚ) (5425517773879,5430283587251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577)⟩,⟨powerIntervalFromScaled (60649959513965459/100000000000000000:ℚ) (4821825458230,4826878499294), powerIntervalFromScaled (687792011080274121/1000000000000000000:ℚ) (5792901928810,5797444998825)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (307948985320812769/500000000000000000:ℚ) (4931206215538,4936214888893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (318714656727812769/500000000000000000:ℚ) (5184679969310,5189572567979)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (2253032735017/10000000000000:ℚ) (1137291675699,1140847377050), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (330449003579/2000000000000:ℚ) (723424156352,726157490051), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (122958809953314119/1000000000000000000:ℚ) (470130261433,472198701826), powerIntervalFromScaled (71728906291241793/200000000000000000:ℚ) (2240689825712,2245507649378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021)⟩,⟨powerIntervalFromScaled (23528507659814119/1000000000000000000:ℚ) (42132703588,42464906582), powerIntervalFromScaled (59661916772721793/200000000000000000:ℚ) (1712729825180,1717074814851)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (26245194079287449/200000000000000000:ℚ) (516941878172,519145513153), powerIntervalFromScaled (9587540572994279/31250000000000000:ℚ) (1784311130037,1788732546598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021), powerIntervalFromScaled (1143864817/1027898880:ℚ) (12624232790192,12637734795565)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31229894680872551/200000000000000000:ℚ) (666200546311,668796802172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (23295205473149271/125000000000000000:ℚ) (862298626057,865338445931), powerIntervalFromScaled (188900552007165701/500000000000000000:ℚ) (2417393053415,2422326781250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (41288860454034299/500000000000000000:ℚ) (263033466333,264411133738), powerIntervalFromScaled (29341582020700729/125000000000000000:ℚ) (1207384974433,1211055812481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1143864817/1027898880:ℚ) (12624232790192,12637734795565), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14265069556588229/125000000000000000:ℚ) (421659598591,423580958576)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (274214350115704321/1000000000000000000:ℚ) (1514723556766,1518834142419), powerIntervalFromScaled (378990299271302759/1000000000000000000:ℚ) (2428500675295,2433441054235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191)⟩,⟨powerIntervalFromScaled (100394740748497241/1000000000000000000:ℚ) (349768110947,351456208413), powerIntervalFromScaled (183280146709495679/1000000000000000000:ℚ) (841579166798,844575440536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (60539423039/51394944000:ℚ) (14290156316170,14313576328050)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (56532756337402759/1000000000000000000:ℚ) (151342458551,152255926580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (299927657740395661/1000000000000000000:ℚ) (1726298269499,1730658071067), powerIntervalFromScaled (409041185912833969/1000000000000000000:ℚ) (2714429237810,2719516600115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (89764579327866031/1000000000000000000:ℚ) (297083092248,298586902401), powerIntervalFromScaled (176374541346604339/1000000000000000000:ℚ) (795727359568,798624629884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60539423039/51394944000:ℚ) (14290156316170,14313576328050), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79831221111333969/1000000000000000000:ℚ) (250370006704,251699180091)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (324355727695456299/1000000000000000000:ℚ) (1935171858940,1939741020630), powerIntervalFromScaled (43784003316063311/100000000000000000:ℚ) (2997652450235,3002842657616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459)⟩,⟨powerIntervalFromScaled (8080237410076689/100000000000000000:ℚ) (254825289012,256171626589), powerIntervalFromScaled (171161019658843701/1000000000000000000:ℚ) (761650480793,764471720317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15463092704922,15494040666931)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10185544394643311/100000000000000000:ℚ) (357216201364,358929385903)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (73842488962924699/200000000000000000:ℚ) (2337648640625,2342532444723), powerIntervalFromScaled (43133569078475211/100000000000000000:ℚ) (2932915302557,2938085529125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162)⟩,⟨powerIntervalFromScaled (9738144042314789/100000000000000000:ℚ) (334560333463,336196492189), powerIntervalFromScaled (29185401018455301/200000000000000000:ℚ) (603547790714,605985816134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15463092704922,15494040666931), powerIntervalFromScaled (126655816393/102789888000:ℚ) (15764164051943,15797111852900)⟩,⟨powerIntervalFromScaled (7116894729724699/200000000000000000:ℚ) (77037319621,77577482426), powerIntervalFromScaled (9195555945065211/100000000000000000:ℚ) (307719523323,309261552715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (190463894204108537/500000000000000000:ℚ) (2446631956557,2451583035610), powerIntervalFromScaled (222143230863167029/500000000000000000:ℚ) (3062249970376,3067458113697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (47304945580882971/500000000000000000:ℚ) (320761815911,322349987975), powerIntervalFromScaled (72088237168241463/500000000000000000:ℚ) (593015636397,595426168577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126655816393/102789888000:ℚ) (15764164051943,15797111852900), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943)⟩,⟨powerIntervalFromScaled (21978272362858537/500000000000000000:ℚ) (104847307865,105535748678), powerIntervalFromScaled (50752675854317029/500000000000000000:ℚ) (355426595921,357133773211)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (392311935434661121/1000000000000000000:ℚ) (2554018047766,2559028589841), powerIntervalFromScaled (456909398702797333/1000000000000000000:ℚ) (3189986530621,3195224417683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441)⟩,⟨powerIntervalFromScaled (92270843945902667/1000000000000000000:ℚ) (309259774256,310807293781), powerIntervalFromScaled (142859660877238879/1000000000000000000:ℚ) (585131495022,587521270369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943), powerIntervalFromScaled (128886604519/102789888000:ℚ) (16375746599644,16412838014500)⟩,⟨powerIntervalFromScaled (51992348270161121/1000000000000000000:ℚ) (133943247518,134775331000), powerIntervalFromScaled (110721910259997333/1000000000000000000:ℚ) (403467541575,405331674213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (403362448759359881/1000000000000000000:ℚ) (2659633685904,2664696380115), powerIntervalFromScaled (234600922391787959/500000000000000000:ℚ) (3315944742895,3321204762929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (45183562442812041/500000000000000000:ℚ) (299996496540,301510829008), powerIntervalFromScaled (141979160216540119/1000000000000000000:ℚ) (579878232260,582254092393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128886604519/102789888000:ℚ) (16375746599644,16412838014500), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504)⟩,⟨powerIntervalFromScaled (59689481916559881/1000000000000000000:ℚ) (163826081277,164796140898), powerIntervalFromScaled (59801307222037959/500000000000000000:ℚ) (451529298880,453542190118)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576)⟩,⟨powerIntervalFromScaled (85201436305321453/200000000000000000:ℚ) (2880213502556,2885365949359), powerIntervalFromScaled (463618150021560869/1000000000000000000:ℚ) (3258539666564,3263790467828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14721941949145,14748083337516)⟩,⟨powerIntervalFromScaled (101184549684439131/1000000000000000000:ℚ) (353789200371,355490869969), powerIntervalFromScaled (25921455295858547/200000000000000000:ℚ) (507666660801,509844011769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504), powerIntervalFromScaled (261119391227/205579776000:ℚ) (16842712854627,16883039320539)⟩,⟨powerIntervalFromScaled (15795166610621453/200000000000000000:ℚ) (246466340786,247780381243), powerIntervalFromScaled (112311048617860869/1000000000000000000:ℚ) (411942371451,413833307484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (431402517125273317/1000000000000000000:ℚ) (2933578156530,2938748598008), powerIntervalFromScaled (234695227448295807/500000000000000000:ℚ) (3317889311240,3323149618422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14721941949145,14748083337516), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943)⟩,⟨powerIntervalFromScaled (50336123541954193/500000000000000000:ℚ) (351179308736,352872176876), powerIntervalFromScaled (129386977883126683/1000000000000000000:ℚ) (506408424471,508582191163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261119391227/205579776000:ℚ) (16842712854627,16883039320539), powerIntervalFromScaled (26223478529/20557977600:ℚ) (16999948558585,17041377864959)⟩,⟨powerIntervalFromScaled (82690112665073317/1000000000000000000:ℚ) (263555848955,264935497623), powerIntervalFromScaled (58187077458845807/500000000000000000:ℚ) (433860753386,435819858401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027)⟩,⟨powerIntervalFromScaled (54589165234476483/125000000000000000:ℚ) (2986406593172,2991593474924), powerIntervalFromScaled (237539239655873523/500000000000000000:ℚ) (3376700840600,3381969063386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14966588766692,14994298126831)⟩,⟨powerIntervalFromScaled (50135259003926477/500000000000000000:ℚ) (349136982600,350822943830), powerIntervalFromScaled (16159622214161017/125000000000000000:ℚ) (505780525704,507952502049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (16999948558585,17041377864959), powerIntervalFromScaled (263350179353/205579776000:ℚ) (17157975418438,17200519883214)⟩,⟨powerIntervalFromScaled (10789827943813983/125000000000000000:ℚ) (280594433169,282037903264), powerIntervalFromScaled (60175828815223523/500000000000000000:ℚ) (455660205940,457685527313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (441939308965274001/1000000000000000000:ℚ) (3038679812641,3043881640535), powerIntervalFromScaled (240340957267872347/500000000000000000:ℚ) (3434954472057,3440229085064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14966588766692,14994298126831), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (49989845972577653/500000000000000000:ℚ) (347660809146,349341767417), powerIntervalFromScaled (129277582139825999/1000000000000000000:ℚ) (505783975199,507955961383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263350179353/205579776000:ℚ) (17157975418438,17200519883214), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517)⟩,⟨powerIntervalFromScaled (89861083034774001/1000000000000000000:ℚ) (297549101577,299054597567), powerIntervalFromScaled (62121626188172347/500000000000000000:ℚ) (477311199080,479400798406)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796)⟩,⟨powerIntervalFromScaled (111770048655314327/250000000000000000:ℚ) (3090379227432,3095594566870), powerIntervalFromScaled (121550113777080251/250000000000000000:ℚ) (3492630824621,3497910366681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272)⟩,⟨powerIntervalFromScaled (24950023761019749/250000000000000000:ℚ) (346750195023,348428062594), powerIntervalFromScaled (32347273556585673/250000000000000000:ℚ) (506420507302,508594308435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517), powerIntervalFromScaled (265580967479/205579776000:ℚ) (17476405022407,17521216931860)⟩,⟨powerIntervalFromScaled (23329302863289327/250000000000000000:ℚ) (314388856146,315954578591), powerIntervalFromScaled (32012159503680251/250000000000000000:ℚ) (498785635239,500937590609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (452135698047084909/1000000000000000000:ℚ) (3141486652277,3146714127449), powerIntervalFromScaled (245816899385074281/500000000000000000:ℚ) (3549710909414,3554993982828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451)⟩,⟨powerIntervalFromScaled (49866025091825719/500000000000000000:ℚ) (346405381900,348082078248), powerIntervalFromScaled (129611813996215091/1000000000000000000:ℚ) (507692587166,509870011942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265580967479/205579776000:ℚ) (17476405022407,17521216931860), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17636808969589,17682773252034)⟩,⟨powerIntervalFromScaled (96686732085984909/1000000000000000000:ℚ) (331084497339,332708646885), powerIntervalFromScaled (65883758287324281/500000000000000000:ℚ) (520056738756,522269146629)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725)⟩,⟨powerIntervalFromScaled (228552770679289109/500000000000000000:ℚ) (3191984294655,3197222587773), powerIntervalFromScaled (124245411598711213/250000000000000000:ℚ) (3606176120727,3611461390511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361)⟩,⟨powerIntervalFromScaled (24943969260388787/250000000000000000:ℚ) (346627459428,348304910161), powerIntervalFromScaled (64973019247610891/500000000000000000:ℚ) (509603416073,511786275408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17636808969589,17682773252034), powerIntervalFromScaled (53562351121/41115955200:ℚ) (17798006478825,17845135625641)⟩,⟨powerIntervalFromScaled (49984685548489109/500000000000000000:ℚ) (347608458786,349289239468), powerIntervalFromScaled (33849898296611213/250000000000000000:ℚ) (541098959377,543369936104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (115497362380704767/250000000000000000:ℚ) (3241854745864,3247102596378), powerIntervalFromScaled (251121850961068197/500000000000000000:ℚ) (3662008227585,3667294420693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (49965946080831803/500000000000000000:ℚ) (347418375513,349098511281), powerIntervalFromScaled (32598015463495233/250000000000000000:ℚ) (512156934907,514347040566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53562351121/41115955200:ℚ) (17798006478825,17845135625641), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115)⟩,⟨powerIntervalFromScaled (25791214367679767/250000000000000000:ℚ) (363934666244,365670288211), powerIntervalFromScaled (69472288008168197/500000000000000000:ℚ) (561887887625,564215570682)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657)⟩,⟨powerIntervalFromScaled (466787150299933217/1000000000000000000:ℚ) (3291080972635,3296337176432), powerIntervalFromScaled (507419672295342107/1000000000000000000:ℚ) (3717189365823,3722475270360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530)⟩,⟨powerIntervalFromScaled (100200409017357893/1000000000000000000:ℚ) (348780943844,350465699233), powerIntervalFromScaled (130950175346166783/1000000000000000000:ℚ) (515357825781,517556988979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115), powerIntervalFromScaled (270042543731/205579776000:ℚ) (18122784566949,18172281088736)⟩,⟨powerIntervalFromScaled (106272922956233217/1000000000000000000:ℚ) (380038416494,381827098244), powerIntervalFromScaled (142402176203242107/1000000000000000000:ℚ) (582400180253,584782729213)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (187/256:ℚ) (5026753561310,5042565845020)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21834985464067,21913343898824)⟩,⟨powerIntervalFromScaled (23907421054736981/50000000000000000:ℚ) (3408577326589,3413849223334), powerIntervalFromScaled (503399952614797131/1000000000000000000:ℚ) (3674312519029,3679598750593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530), powerIntervalFromScaled (42234112239/34263296000:ℚ) (15776789277255,15809821523752)⟩,⟨powerIntervalFromScaled (106952284892402869/1000000000000000000:ℚ) (383587467768,385387709496), powerIntervalFromScaled (6248531026903019/50000000000000000:ℚ) (481392850101,483494406681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (270042543731/205579776000:ℚ) (18122784566949,18172281088736), powerIntervalFromScaled (21648019261/16446382080:ℚ) (18204475994648,18254572234416)⟩,⟨powerIntervalFromScaled (5797167445891981/50000000000000000:ℚ) (431519884714,433471786855), powerIntervalFromScaled (137522786173997131/1000000000000000000:ℚ) (553520464353,555825458960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5026753561310,5042565845020), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21834985464067,21913343898824), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (240256695859936927/500000000000000000:ℚ) (3433197933808,3438472374996), powerIntervalFromScaled (50589173231103261/100000000000000000:ℚ) (3700872974998,3706159088133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42234112239/34263296000:ℚ) (15776789277255,15809821523752), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934)⟩,⟨powerIntervalFromScaled (10719927316196739/100000000000000000:ℚ) (384880326788,386684767841), powerIntervalFromScaled (62653113480663073/500000000000000000:ℚ) (483279797901,485386865448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21648019261/16446382080:ℚ) (18204475994648,18254572234416), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18286366332509,18337065450646)⟩,⟨powerIntervalFromScaled (58731222388986927/500000000000000000:ℚ) (439791890734,441769164698), powerIntervalFromScaled (13915457270923261/100000000000000000:ℚ) (563127088276,565458116135)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (590512181267/411159552000:ℚ) (22015891641510,22095735567078)⟩,⟨powerIntervalFromScaled (60357085408901171/125000000000000000:ℚ) (3457647736498,3462924453550), powerIntervalFromScaled (508361803319906491/1000000000000000000:ℚ) (3727261329729,3732547054139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934), powerIntervalFromScaled (127168078843/102789888000:ℚ) (15903489414744,15937371689643)⟩,⟨powerIntervalFromScaled (107474584423593509/1000000000000000000:ℚ) (386323053586,388132173363), powerIntervalFromScaled (15708749371673829/125000000000000000:ℚ) (485327704008,487440740608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18286366332509,18337065450646), powerIntervalFromScaled (543431269651/411159552000:ℚ) (18368455654258,18419760816486)⟩,⟨powerIntervalFromScaled (14869945081363671/125000000000000000:ℚ) (447992366260,449994571430), powerIntervalFromScaled (140764328260706491/1000000000000000000:ℚ) (572654783725,575011397867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (22015891641510,22095735567078), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (121294565658087467/250000000000000000:ℚ) (3481924729953,3487203461124), powerIntervalFromScaled (510810130188861039/1000000000000000000:ℚ) (3753475493227,3758760565863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127168078843/102789888000:ℚ) (15903489414744,15937371689643), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373)⟩,⟨powerIntervalFromScaled (107778256659238961/1000000000000000000:ℚ) (387916369070,389730646910), powerIntervalFromScaled (31515490011062533/250000000000000000:ℚ) (487537396671,489656859929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543431269651/411159552000:ℚ) (18368455654258,18419760816486), powerIntervalFromScaled (272273331857/205579776000:ℚ) (18450744033501,18502658410866)⟩,⟨powerIntervalFromScaled (30108665976787467/250000000000000000:ℚ) (456118705869,458145403560), powerIntervalFromScaled (142352017890061039/1000000000000000000:ℚ) (582100965271,584482721463)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (592742969393/411159552000:ℚ) (22197606046466,22278949020667)⟩,⟨powerIntervalFromScaled (243739048424693353/500000000000000000:ℚ) (3506026931075,3511307421407), powerIntervalFromScaled (513236677638528603/1000000000000000000:ℚ) (3779513396932,3784797561937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373), powerIntervalFromScaled (127633820969/102789888000:ℚ) (16030738291040,16065478967548)⟩,⟨powerIntervalFromScaled (108110327673371397/1000000000000000000:ℚ) (389661046602,391480961698), powerIntervalFromScaled (63241078738956647/500000000000000000:ℚ) (489909751230,492036098178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (272273331857/205579776000:ℚ) (18450744033501,18502658410866), powerIntervalFromScaled (545662057777/411159552000:ℚ) (18533231543717,18585758312585)⟩,⟨powerIntervalFromScaled (60943861039093353/500000000000000000:ℚ) (464168365944,466219119448), powerIntervalFromScaled (143917606830328603/1000000000000000000:ℚ) (591463102938,593869559710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (22197606046466,22278949020667), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (244878076564560057/500000000000000000:ℚ) (3529952378176,3535234379440), powerIntervalFromScaled (128910352640144059/250000000000000000:ℚ) (3805372993516,3810656002174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127633820969/102789888000:ℚ) (16030738291040,16065478967548), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (27117708773880941/250000000000000000:ℚ) (391557911840,393383943161), powerIntervalFromScaled (63465311206739943/500000000000000000:ℚ) (492445689917,494579376924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545662057777/411159552000:ℚ) (18533231543717,18585758312585), powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311)⟩,⟨powerIntervalFromScaled (61659351427110057/500000000000000000:ℚ) (472138862826,474213237457), powerIntervalFromScaled (36365265120919059/250000000000000000:ℚ) (600738720715,603169439377)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22380129227673,22462984848543)⟩,⟨powerIntervalFromScaled (98402479767583749/200000000000000000:ℚ) (3553699130790,3558982401431), powerIntervalFromScaled (518024294015801391/1000000000000000000:ℚ) (3831052256697,3836333867377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (8539970873/6852659200:ℚ) (16158536267351,16194143744567)⟩,⟨powerIntervalFromScaled (108859816381798609/1000000000000000000:ℚ) (393607842536,395440468745), powerIntervalFromScaled (25481477965356251/200000000000000000:ℚ) (495146181641,497287664318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311), powerIntervalFromScaled (547892845903/411159552000:ℚ) (18698804250373,18752565352583)⟩,⟨powerIntervalFromScaled (24945514816683749/200000000000000000:ℚ) (480027771079,482125334209), powerIntervalFromScaled (146982344419801391/1000000000000000000:ℚ) (609925395152,612379939812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22380129227673,22462984848543), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395)⟩,⟨powerIntervalFromScaled (494246801499789831/1000000000000000000:ℚ) (3577265269478,3582549574564), powerIntervalFromScaled (520385293233204231/1000000000000000000:ℚ) (3856549181060,3861829159167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8539970873/6852659200:ℚ) (16158536267351,16194143744567), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899)⟩,⟨powerIntervalFromScaled (109277308816395769/1000000000000000000:ℚ) (395811768311,397651467675), powerIntervalFromScaled (127912494532410169/1000000000000000000:ℚ) (498012241742,500161974846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (547892845903/411159552000:ℚ) (18698804250373,18752565352583), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18781889593158,18836272647808)⟩,⟨powerIntervalFromScaled (126114303769789831/1000000000000000000:ℚ) (487832721860,489953042946), powerIntervalFromScaled (148481424374504231/1000000000000000000:ℚ) (619020754040,621498691610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22563461732178,22647843637864)⟩,⟨powerIntervalFromScaled (248229664397356593/500000000000000000:ℚ) (3600648895651,3605934006817), powerIntervalFromScaled (13068109340190487/25000000000000000:ℚ) (3881861781878,3887139899792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899), powerIntervalFromScaled (7562665013/6046464000:ℚ) (16286883703802,16323366406654)⟩,⟨powerIntervalFromScaled (2743083737834513/25000000000000000:ℚ) (398170670380,400017920687), powerIntervalFromScaled (64222985592393407/500000000000000000:ℚ) (501044931715,503203369058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18781889593158,18836272647808), powerIntervalFromScaled (550123634029/411159552000:ℚ) (18865174359609,18920182564265)⟩,⟨powerIntervalFromScaled (63739430035856593/500000000000000000:ℚ) (495551401369,497694051984), powerIntervalFromScaled (3748956656192987/25000000000000000:ℚ) (628022475143,630523375349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22563461732178,22647843637864), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (498649948557675209/1000000000000000000:ℚ) (3623848131393,3629133826786), powerIntervalFromScaled (262520750349250751/500000000000000000:ℚ) (3906988094941,3912264131967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562665013/6046464000:ℚ) (16286883703802,16323366406654), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899)⟩,⟨powerIntervalFromScaled (55098987709049249/500000000000000000:ℚ) (400685581255,402540859727), powerIntervalFromScaled (129007854279924791/1000000000000000000:ℚ) (504245358920,506412953266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550123634029/411159552000:ℚ) (18865174359609,18920182564265), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105)⟩,⟨powerIntervalFromScaled (128821211300775209/1000000000000000000:ℚ) (503181549404,505346103253), powerIntervalFromScaled (75706418051250751/500000000000000000:ℚ) (636928285019,639451720400)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22747604105348,22833525974005)⟩,⟨powerIntervalFromScaled (250409314388245059/500000000000000000:ℚ) (3646861119289,3652147183511), powerIntervalFromScaled (52733664022828169/100000000000000000:ℚ) (3931926176386,3937199918700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899), powerIntervalFromScaled (129031047347/102789888000:ℚ) (16415780959449,16453147338631)⟩,⟨powerIntervalFromScaled (11070122330911831/100000000000000000:ℚ) (403357584411,405221367613), powerIntervalFromScaled (64799089078404941/500000000000000000:ℚ) (507614676260,509791879231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105), powerIntervalFromScaled (110470884431/82231910400:ℚ) (19032342454857,19088610573351)⟩,⟨powerIntervalFromScaled (65070662959895059/500000000000000000:ℚ) (510720957986,512906990920), powerIntervalFromScaled (15284510016288169/100000000000000000:ℚ) (645735957880,648281503792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22747604105348,22833525974005), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581)⟩,⟨powerIntervalFromScaled (15717666799710037/31250000000000000:ℚ) (3669686022255,3674972246311), powerIntervalFromScaled (529609758080702469/1000000000000000000:ℚ) (3956674102539,3961945343128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129031047347/102789888000:ℚ) (16415780959449,16453147338631), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775)⟩,⟨powerIntervalFromScaled (111233129799897531/1000000000000000000:ℚ) (406187813924,408060577671), powerIntervalFromScaled (2034640265612169/15625000000000000:ℚ) (511154081837,513341343811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110470884431/82231910400:ℚ) (19032342454857,19088610573351), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19116225929027,19173128821896)⟩,⟨powerIntervalFromScaled (2053737070962831/15625000000000000:ℚ) (518167470056,520374560088), powerIntervalFromScaled (154255024812202469/1000000000000000000:ℚ) (654443314525,657010549132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22932556890884,23020032440578)⟩,⟨powerIntervalFromScaled (252545021645157367/500000000000000000:ℚ) (3692321023384,3697607204623), powerIntervalFromScaled (132965205074816017/250000000000000000:ℚ) (3981229969753,3986498508364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775), powerIntervalFromScaled (43165596491/34263296000:ℚ) (16545228392282,16583486924190)⟩,⟨powerIntervalFromScaled (27948432834883983/250000000000000000:ℚ) (409177454069,411059673337), powerIntervalFromScaled (65432142418342633/500000000000000000:ℚ) (514864818594,517062588603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19116225929027,19173128821896), powerIntervalFromScaled (554585210281/411159552000:ℚ) (19200309117611,19257850003507)⟩,⟨powerIntervalFromScaled (66357359963807367/500000000000000000:ℚ) (525518978258,527746705566), powerIntervalFromScaled (38910644148041017/250000000000000000:ℚ) (663048221329,665636725596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22932556890884,23020032440578), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (253596357156867077/500000000000000000:ℚ) (3714764325782,3720050267841), powerIntervalFromScaled (267044896542747339/500000000000000000:ℚ) (4005591894253,4010857537333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43165596491/34263296000:ℚ) (16545228392282,16583486924190), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (56191532107852661/500000000000000000:ℚ) (412327738909,414219887736), powerIntervalFromScaled (65770067773232923/500000000000000000:ℚ) (518748173923,520956899552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554585210281/411159552000:ℚ) (19200309117611,19257850003507), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826)⟩,⟨powerIntervalFromScaled (66983968493217077/500000000000000000:ℚ) (532773423778,535021370707), powerIntervalFromScaled (78503861100447339/500000000000000000:ℚ) (671548589267,674157946953)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (603896910023/411159552000:ℚ) (23118320630827,23207363619433)⟩,⟨powerIntervalFromScaled (509273319246906661/1000000000000000000:ℚ) (3737014152417,3742299665163), powerIntervalFromScaled (536296642798235531/1000000000000000000:ℚ) (4029758011996,4035020572641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (129962531599/102789888000:ℚ) (16675226359233,16714385545905)⟩,⟨powerIntervalFromScaled (113001164554564469/1000000000000000000:ℚ) (415639951829,417542503222), powerIntervalFromScaled (132244562854593339/1000000000000000000:ℚ) (522805479265,525025606546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826), powerIntervalFromScaled (556815998407/411159552000:ℚ) (19369074927444,19427901476364)⟩,⟨powerIntervalFromScaled (135198792772206661/1000000000000000000:ℚ) (539928795241,542196546308), powerIntervalFromScaled (158350428491335531/1000000000000000000:ℚ) (679942373008,682572170647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (23118320630827,23207363619433), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318)⟩,⟨powerIntervalFromScaled (63916478352716471/125000000000000000:ℚ) (3759068745972,3764353645448), powerIntervalFromScaled (538481335951023827/1000000000000000000:ℚ) (4053726478514,4058985776406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129962531599/102789888000:ℚ) (16675226359233,16714385545905), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570)⟩,⟨powerIntervalFromScaled (113648068323776173/1000000000000000000:ℚ) (419115425074,421028850908), powerIntervalFromScaled (16622200042208529/125000000000000000:ℚ) (527038109687,529270082995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (556815998407/411159552000:ℚ) (19369074927444,19427901476364), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19453757693110,19513231922512)⟩,⟨powerIntervalFromScaled (17050907060428971/125000000000000000:ℚ) (546983127679,549270269563), powerIntervalFromScaled (159670662470423827/1000000000000000000:ℚ) (688227570037,690877396927)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (126510879187976909/250000000000000000:ℚ) (3702492823364,3707778920401), powerIntervalFromScaled (550082629319126737/1000000000000000000:ℚ) (4181751047858,4186989501332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410)⟩,⟨powerIntervalFromScaled (107729919315473263/1000000000000000000:ℚ) (387662613444,389476070429), powerIntervalFromScaled (35265992646623091/250000000000000000:ℚ) (574433824774,576795191064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19453757693110,19513231922512), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558)⟩,⟨powerIntervalFromScaled (32567152074726909/250000000000000000:ℚ) (511449751931,513637852600), powerIntervalFromScaled (169542092199326737/1000000000000000000:ℚ) (751164620189,753962027116)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500)⟩,⟨powerIntervalFromScaled (254982373005418249/500000000000000000:ℚ) (3744417460340,3749702788007), powerIntervalFromScaled (554382248767190491/1000000000000000000:ℚ) (4229515815866,4234745041753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984)⟩,⟨powerIntervalFromScaled (109140061384409509/1000000000000000000:ℚ) (395086817710,396924192414), powerIntervalFromScaled (71379208124431751/500000000000000000:ℚ) (584526689331,586914866096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19794489506757,19856586906565)⟩,⟨powerIntervalFromScaled (66244140213318249/500000000000000000:ℚ) (524211537301,526435605225), powerIntervalFromScaled (172110590873690491/1000000000000000000:ℚ) (767822122889,770657292204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (32112308896398183/62500000000000000:ℚ) (3785533317969,3790817236408), powerIntervalFromScaled (13964818530176873/25000000000000000:ℚ) (4276455448624,4281674851815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (2766649183178127/25000000000000000:ℚ) (403170210327,405033397968), powerIntervalFromScaled (9035498930389317/62500000000000000:ℚ) (595366101946,597782792981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19794489506757,19856586906565), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151)⟩,⟨powerIntervalFromScaled (8413609260129433/62500000000000000:ℚ) (536547250437,538805659428), powerIntervalFromScaled (4364717732191873/25000000000000000:ℚ) (784001949341,786873300100)⟩⟩])

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384)⟩,⟨powerIntervalFromScaled (64692482875745447/125000000000000000:ℚ) (3825827364484,3831109279688), powerIntervalFromScaled (281356922643439859/500000000000000000:ℚ) (4322556004070,4327765040150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087)⟩,⟨powerIntervalFromScaled (56153959071410141/500000000000000000:ℚ) (411925622328,413816505637), powerIntervalFromScaled (18311616443029553/125000000000000000:ℚ) (606965164405,609412053490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20138425961117,20203198698959)⟩,⟨powerIntervalFromScaled (17082096553320447/125000000000000000:ℚ) (548443244113,550734383119), powerIntervalFromScaled (88488094972189859/500000000000000000:ℚ) (799689969944,802595943395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (260596633714197933/500000000000000000:ℚ) (3865286869666,3870566232531), powerIntervalFromScaled (566745301981710239/1000000000000000000:ℚ) (4367803836333,4373002010637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776)⟩,⟨powerIntervalFromScaled (114066192441989761/1000000000000000000:ℚ) (421366622103,423287069553), powerIntervalFromScaled (74266760521402067/500000000000000000:ℚ) (619337600316,621816349318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20138425961117,20203198698959), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679)⟩,⟨powerIntervalFromScaled (69302558141897933/500000000000000000:ℚ) (559886535851,562208808624), powerIntervalFromScaled (179272777648310239/1000000000000000000:ℚ) (814872639948,817811698971)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950)⟩,⟨powerIntervalFromScaled (3279730732274563/6250000000000000:ℚ) (3903899401171,3909175706532), powerIntervalFromScaled (142671713638153127/250000000000000000:ℚ) (4412185592187,4417372458856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537)⟩,⟨powerIntervalFromScaled (28985266622171873/250000000000000000:ℚ) (431507493298,433459357262), powerIntervalFromScaled (58863284381707/390625000000000:ℚ) (632497738573,635009985507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20485571617564,20553072193052)⟩,⟨powerIntervalFromScaled (877890905623313/6250000000000000:ℚ) (570864785862,573216610556), powerIntervalFromScaled (45369554865703127/250000000000000000:ℚ) (829536982528,832507611032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (13205764396426059/25000000000000000:ℚ) (3941652821086,3946925606748), powerIntervalFromScaled (287269124252567961/500000000000000000:ℚ) (4455688207694,4460863368710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (58966407120982039/500000000000000000:ℚ) (442363211951,444348326793), powerIntervalFromScaled (3824066173871441/25000000000000000:ℚ) (646460496342,649007853384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20485571617564,20553072193052), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894)⟩,⟨powerIntervalFromScaled (3555720637641059/25000000000000000:ℚ) (581366277257,583746085957), powerIntervalFromScaled (91796132335317961/500000000000000000:ℚ) (843670573445,846671275707)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264)⟩,⟨powerIntervalFromScaled (53161400920445571/100000000000000000:ℚ) (3978535282671,3983804128435), powerIntervalFromScaled (289149615774617129/500000000000000000:ℚ) (4498298905035,4503462009257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17802486909343,17849648529807)⟩,⟨powerIntervalFromScaled (60020853698232871/500000000000000000:ℚ) (453949423060,455969603161), powerIntervalFromScaled (15535169023454429/100000000000000000:ℚ) (661241361689,663825413153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20835931008131,20906212251103)⟩,⟨powerIntervalFromScaled (14390372736095571/100000000000000000:ℚ) (591379898286,593786136480), powerIntervalFromScaled (92807332366567129/500000000000000000:ℚ) (857261527094,860290827060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760)⟩,⟨powerIntervalFromScaled (534906984919990071/1000000000000000000:ℚ) (4014535227324,4019799753997), powerIntervalFromScaled (72746194195069777/125000000000000000:ℚ) (4540005189530,4545155931716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17802486909343,17849648529807), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939)⟩,⟨powerIntervalFromScaled (15283501927692723/125000000000000000:ℚ) (466282416773,468339454484), powerIntervalFromScaled (157857388161509929/1000000000000000000:ℚ) (676856375950,679478676221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20835931008131,20906212251103), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673)⟩,⟨powerIntervalFromScaled (145487021717290071/1000000000000000000:ℚ) (600895126425,603326252415), powerIntervalFromScaled (23443146656482277/125000000000000000:ℚ) (870298483870,873354924415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25117936250809,25224277910823)⟩,⟨powerIntervalFromScaled (269054636349368967/500000000000000000:ℚ) (4049641381710,4054901250111), powerIntervalFromScaled (585548966542662883/1000000000000000000:ℚ) (4580794846835,4585932966660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939), powerIntervalFromScaled (67426411961/51394944000:ℚ) (18073532418722,18122668189401)⟩,⟨powerIntervalFromScaled (124612005599537117/1000000000000000000:ℚ) (479379104369,481474767907), powerIntervalFromScaled (80239994501781033/500000000000000000:ℚ) (693322115946,695984187378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673), powerIntervalFromScaled (58023927373/41115955200:ℚ) (21189508635917,21262623704710)⟩,⟨powerIntervalFromScaled (73489240891968967/500000000000000000:ℚ) (609902014139,612356498414), powerIntervalFromScaled (189383545931362883/1000000000000000000:ℚ) (882770598724,885852740879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25117936250809,25224277910823), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (541220644183193181/1000000000000000000:ℚ) (4083842755080,4089097665038), powerIntervalFromScaled (294518612295215059/500000000000000000:ℚ) (4620655940308,4625781221367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (18073532418722,18122668189401), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (63536971531434941/500000000000000000:ℚ) (493256994180,495393025464), powerIntervalFromScaled (163219739025506819/1000000000000000000:ℚ) (710655676135,713359006911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58023927373/41115955200:ℚ) (21189508635917,21262623704710), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444)⟩,⟨powerIntervalFromScaled (148377882693993181/1000000000000000000:ℚ) (618391176182,620867500733), powerIntervalFromScaled (95564770271315059/500000000000000000:ℚ) (894667530817,897773952957)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017)⟩,⟨powerIntervalFromScaled (527575159721428271/1000000000000000000:ℚ) (3934520696008,3939794186516), powerIntervalFromScaled (153071542941107311/250000000000000000:ℚ) (4889079904627,4894106082124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564)⟩,⟨powerIntervalFromScaled (28951460145217689/250000000000000000:ℚ) (430773545172,432723146979), powerIntervalFromScaled (182742595731271729/1000000000000000000:ℚ) (837981031958,840969669186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617)⟩,⟨powerIntervalFromScaled (133019288262228271/1000000000000000000:ℚ) (527279142213,529511788631), powerIntervalFromScaled (52722576506107311/250000000000000000:ℚ) (1032739635244,1036111920872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (532994216700056541/1000000000000000000:ℚ) (3993611771741,3998878865380), powerIntervalFromScaled (309485687980370263/500000000000000000:ℚ) (4967142335634,4972135668534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (60604439877029737/500000000000000000:ℚ) (460402200101,462441723939), powerIntervalFromScaled (189157106588343459/1000000000000000000:ℚ) (881231349341,884310333313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995)⟩,⟨powerIntervalFromScaled (135008720865356541/1000000000000000000:ℚ) (538821885679,541086582092), powerIntervalFromScaled (107041239749320263/500000000000000000:ℚ) (1055621551516,1059035229490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898)⟩,⟨powerIntervalFromScaled (538044948307698077/1000000000000000000:ℚ) (4048935258491,4054195224907), powerIntervalFromScaled (625288330467553797/1000000000000000000:ℚ) (5041261059195,5046221576661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863)⟩,⟨powerIntervalFromScaled (127087719035946203/1000000000000000000:ℚ) (493334998824,495471255401), powerIntervalFromScaled (196045158627501923/1000000000000000000:ℚ) (928429300937,931603396487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183)⟩,⟨powerIntervalFromScaled (136625311540198077/1000000000000000000:ℚ) (548259073990,550549709132), powerIntervalFromScaled (216901582796053797/1000000000000000000:ℚ) (1075959884298,1079409753943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (54272562383692663/100000000000000000:ℚ) (4100418485285,4105670843969), powerIntervalFromScaled (315617576879558497/500000000000000000:ℚ) (5111351567417,5116279613627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (66722195395491503/500000000000000000:ℚ) (529738990469,531978497229), powerIntervalFromScaled (20340862342187337/100000000000000000:ℚ) (979732691118,983006259729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982)⟩,⟨powerIntervalFromScaled (13786735649242663/100000000000000000:ℚ) (555544680574,557855180483), powerIntervalFromScaled (109672881280308497/500000000000000000:ℚ) (1093691808563,1097172780194)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170)⟩,⟨powerIntervalFromScaled (273517269909006227/500000000000000000:ℚ) (4147993123717,4153237626937), powerIntervalFromScaled (318404997029198209/500000000000000000:ℚ) (5177333504123,5182229721575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149)⟩,⟨powerIntervalFromScaled (70140448371851791/500000000000000000:ℚ) (569788207922,572137148156), powerIntervalFromScaled (105624672229093773/500000000000000000:ℚ) (1035305390888,1038682353860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780)⟩,⟨powerIntervalFromScaled (69366589405706227/500000000000000000:ℚ) (560641289924,562965604243), powerIntervalFromScaled (110706597409698209/500000000000000000:ℚ) (1108761483431,1112268562101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402)⟩,⟨powerIntervalFromScaled (137742504788954879/250000000000000000:ℚ) (4191595145941,4196831761437), powerIntervalFromScaled (642011028386148127/1000000000000000000:ℚ) (5239130619234,5243995931826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (147599208941151873/1000000000000000000:ℚ) (613662966508,616127147525), powerIntervalFromScaled (54892284502670121/250000000000000000:ℚ) (1095316882727,1098800683967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935)⟩,⟨powerIntervalFromScaled (34805281903804879/250000000000000000:ℚ) (563520011114,565852098715), powerIntervalFromScaled (223102084039448127/1000000000000000000:ℚ) (1121119947837,1124648216528)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (258236123356937231/500000000000000000:ℚ) (3814320373400,3819602923121), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (133213978784112769/500000000000000000:ℚ) (1452393474023,1456422785153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (50635706820437231/500000000000000000:ℚ) (354232325206,355935486414), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T27Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T27Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T27Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T27Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T27Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T27Pack4Fast.wy smallRowParametersB8T27Pack4Fast.wz smallRowParametersB8T27Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T28Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7862156273129/8000000000000:ℚ),(4910596273129/8000000000000:ℚ),(-186391/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (977915781444502759/1000000000000000000:ℚ) (9679492347040,9679945124102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326), powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143)⟩,⟨powerIntervalFromScaled (104601330726724271/125000000000000000:ℚ) (7711432917268,7714311107752), powerIntervalFromScaled (30836104181119279/31250000000000000:ℚ) (9807386300918,9807660200773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354)⟩,⟨powerIntervalFromScaled (102266154149086771/125000000000000000:ℚ) (7461599969489,7464737917122), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (97322872952674271/125000000000000000:ℚ) (6941363274054,6945003125262), powerIntervalFromScaled (29844122824894279/31250000000000000:ℚ) (9350579357655,9351480956752)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143), powerIntervalFromScaled (4497381843/17131648000:ℚ) (534517289217,541714114065)⟩,⟨powerIntervalFromScaled (188120479165498207/200000000000000000:ℚ) (9145491175383,9146664268040), powerIntervalFromScaled (977488008977757037/1000000000000000000:ℚ) (9673316578616,9673777932263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354), powerIntervalFromScaled (310303069/1027898880:ℚ) (725838724964,734584530206)⟩,⟨powerIntervalFromScaled (184263070842678207/200000000000000000:ℚ) (8873232172539,8874755463358), powerIntervalFromScaled (958975214811157037/1000000000000000000:ℚ) (9407238299433,9408063750746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (4497381843/17131648000:ℚ) (534517289217,541714114065), powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024)⟩,⟨powerIntervalFromScaled (949737989777033409/1000000000000000000:ℚ) (9275350475453,9276352418427), powerIntervalFromScaled (985948319884816351/1000000000000000000:ℚ) (9795688237744,9795978598783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (725838724964,734584530206), powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773)⟩,⟨powerIntervalFromScaled (930204004302133409/1000000000000000000:ℚ) (8998384304526,8999748082028), powerIntervalFromScaled (966816176310116351/1000000000000000000:ℚ) (9519648880699,9520321810154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (877677131847833409/1000000000000000000:ℚ) (8266878674703,8269138279817), powerIntervalFromScaled (921298773459216351/1000000000000000000:ℚ) (8872999231156,8874522816522)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024), powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035)⟩,⟨powerIntervalFromScaled (477410283167720491/500000000000000000:ℚ) (9347846350503,9348751610250), powerIntervalFromScaled (990424821076227123/1000000000000000000:ℚ) (9860632648880,9860831369539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068)⟩,⟨powerIntervalFromScaled (467705470516070491/500000000000000000:ℚ) (9071953484247,9073222326526), powerIntervalFromScaled (971030026814527123/1000000000000000000:ℚ) (9580233217530,9580823153628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035), powerIntervalFromScaled (34400359483/102789888000:ℚ) (909707065849,919719600674)⟩,⟨powerIntervalFromScaled (60295356697532877/62500000000000000:ℚ) (9489638196450,9490352032433), powerIntervalFromScaled (983239541014628227/1000000000000000000:ℚ) (9756455275807,9756800697980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1100619649327,1111765895631)⟩,⟨powerIntervalFromScaled (59095067354051627/62500000000000000:ℚ) (9215336991052,9216418355804), powerIntervalFromScaled (963952090317928227/1000000000000000000:ℚ) (9478539743367,9479268672819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141)⟩,⟨powerIntervalFromScaled (55125562913364127/62500000000000000:ℚ) (8326464672513,8328654673330), powerIntervalFromScaled (904503346111428227/1000000000000000000:ℚ) (8638032755242,8639848942720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (34400359483/102789888000:ℚ) (909707065849,919719600674), powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316)⟩,⟨powerIntervalFromScaled (482088783397158089/500000000000000000:ℚ) (9481774049687,9482498582530), powerIntervalFromScaled (982559331753185881/1000000000000000000:ℚ) (9746611154292,9746970356638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1100619649327,1111765895631), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (472637455009408089/500000000000000000:ℚ) (9211837413109,9212923391941), powerIntervalFromScaled (963468073405385881/1000000000000000000:ℚ) (9471598022813,9472336383268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (438930015145058089/500000000000000000:ℚ) (8269391765445,8271648447349), powerIntervalFromScaled (900233908029885881/1000000000000000000:ℚ) (8578620616772,8580509347592)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316), powerIntervalFromScaled (37366786853/102789888000:ℚ) (1090366355886,1101455837428)⟩,⟨powerIntervalFromScaled (962628409704731759/1000000000000000000:ℚ) (9459559447231,9460314145960), powerIntervalFromScaled (7663180284864477/7812500000000000:ℚ) (9722423238551,9722816239476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1274435548071,1286480427721)⟩,⟨powerIntervalFromScaled (944125950675431759/1000000000000000000:ℚ) (9195509062945,9196616544960), powerIntervalFromScaled (15032638891763329/15625000000000000:ℚ) (9451826677405,9452591859155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (16379004919/34263296000:ℚ) (1986158218587,2000871774988)⟩,⟨powerIntervalFromScaled (872686815948731759/1000000000000000000:ℚ) (8198402713821,8200741546904), powerIntervalFromScaled (27967096102448533/31250000000000000:ℚ) (8505229702043,8507207229392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (37366786853/102789888000:ℚ) (1090366355886,1101455837428), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263)⟩,⟨powerIntervalFromScaled (480040524957045133/500000000000000000:ℚ) (9423066465020,9423870556218), powerIntervalFromScaled (195645189664375327/200000000000000000:ℚ) (9683971013912,9684417567700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1274435548071,1286480427721), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190)⟩,⟨powerIntervalFromScaled (471039103460695133/500000000000000000:ℚ) (9166430302144,9167575975650), powerIntervalFromScaled (191963805820675327/200000000000000000:ℚ) (9419315322351,9420124479167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (1986158218587,2000871774988), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (433246420259095133/500000000000000000:ℚ) (8113659980264,8116095725756), powerIntervalFromScaled (177729352410355327/200000000000000000:ℚ) (8418029243813,8420111094686)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502)⟩,⟨powerIntervalFromScaled (236470445207493289/250000000000000000:ℚ) (9220465588140,9221540187562), powerIntervalFromScaled (980106093999929659/1000000000000000000:ℚ) (9711133390645,9711542137726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (232295237724518289/250000000000000000:ℚ) (8983951667928,8985333968622), powerIntervalFromScaled (962189901485429659/1000000000000000000:ℚ) (9453274303417,9454037523366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (211233779055818289/250000000000000000:ℚ) (7820888496631,7823649203389), powerIntervalFromScaled (886863809010929659/1000000000000000000:ℚ) (8393403359881,8395514438275)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584)⟩,⟨powerIntervalFromScaled (91038544343895459/100000000000000000:ℚ) (8720097010059,8721812032561), powerIntervalFromScaled (976319414153974121/1000000000000000000:ℚ) (9656451847471,9656936593166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (89752905552505459/100000000000000000:ℚ) (8541047540170,8542981844078), powerIntervalFromScaled (959687837874874121/1000000000000000000:ℚ) (9417437338776,9418249030853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (470576273131162769/500000000000000000:ℚ) (9153295068124,9154457949848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124)⟩,⟨powerIntervalFromScaled (1236441178469/2500000000000:ℚ) (3580746426498,3586030865457), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (216916541691/400000000000:ℚ) (4095633306172,4100886411267), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (88219296023914119/1000000000000000000:ℚ) (289652419300,291129204772), powerIntervalFromScaled (93094554695625729/125000000000000000:ℚ) (6505867491586,6509884621748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (215413036573114119/1000000000000000000:ℚ) (1065205604574,1068636406755), powerIntervalFromScaled (99072663738750729/125000000000000000:ℚ) (7124159854280,7127629517731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13746470812068,13766550078076)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (219638029556241463/500000000000000000:ℚ) (3012004869310,3017199233004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (177798607233697241/1000000000000000000:ℚ) (805116621290,808034467550), powerIntervalFromScaled (283087134759641463/500000000000000000:ℚ) (4361385740037,4366585496127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (317845356701602759/1000000000000000000:ℚ) (1878773941578,1883289922364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13746470812068,13766550078076), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177678685155339943/500000000000000000:ℚ) (2210795159756,2215591436004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (75729232319102667/1000000000000000000:ℚ) (231827134589,233083619030), powerIntervalFromScaled (266980381744339943/500000000000000000:ℚ) (4004180370074,4009446186739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516889062078497333/1000000000000000000:ℚ) (3818811599239,3824093907228)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (34185525937/25697472000:ℚ) (18630094771165,18683342822963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9595865473995567/62500000000000000:ℚ) (649984914738,652541065127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (134242928099898609/1000000000000000000:ℚ) (534369432678,536621808854), powerIntervalFromScaled (24530427512814317/62500000000000000:ℚ) (2555679198815,2560690609053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429)⟩,⟨powerIntervalFromScaled (12245698890985683/62500000000000000:ℚ) (927642037195,930814575091), powerIntervalFromScaled (510387930604401391/1000000000000000000:ℚ) (3748950893537,3754236097492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (34185525937/25697472000:ℚ) (18630094771165,18683342822963), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103555613400389859/500000000000000000:ℚ) (1005855480744,1009178201047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (51588255247710141/500000000000000000:ℚ) (363994633225,365730454652), powerIntervalFromScaled (379931911043806819/1000000000000000000:ℚ) (2437307106370,2442252706597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (259866427265393181/1000000000000000000:ℚ) (1400512384098,1404471118817), powerIntervalFromScaled (297920056212339859/500000000000000000:ℚ) (4698705655870,4703804372495)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22335667020687,22418153528015)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68091783541057311/250000000000000000:ℚ) (1499862176202,1503953724166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (19038708496417689/250000000000000000:ℚ) (233730111588,234994151459), powerIntervalFromScaled (37160565843897337/100000000000000000:ℚ) (2359784654796,2364682703386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (32189631677992663/100000000000000000:ℚ) (1913804899943,1918354195219), powerIntervalFromScaled (169909328546132311/250000000000000000:ℚ) (5692986547791,5697593598268)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22335667020687,22418153528015), powerIntervalFromScaled (25262373433/17131648000:ℚ) (23319085666518,23409830434495)⟩,⟨powerIntervalFromScaled (13399204010954879/250000000000000000:ℚ) (140015212945,140876048130), powerIntervalFromScaled (117119320545448209/500000000000000000:ℚ) (1203680101513,1207345003431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (67125218676101791/500000000000000000:ℚ) (534413036352,536665533441), powerIntervalFromScaled (73046709161545121/250000000000000000:ℚ) (1661693233578,1665981115567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490)⟩,⟨powerIntervalFromScaled (114339361718604879/250000000000000000:ℚ) (3194550594794,3199789406891), powerIntervalFromScaled (325415339595198209/500000000000000000:ℚ) (5344448380834,5349258619711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/17131648000:ℚ) (23319085666518,23409830434495), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (38264283325787231/500000000000000000:ℚ) (235405197181,236675869191), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (144497439133562769/500000000000000000:ℚ) (1635279708669,1639537154474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (244726118127837231/500000000000000000:ℚ) (3526757512811,3532039325820), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T28Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T28Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (77850711665510057/500000000000000000:ℚ) (663413940213,666003344890), powerIntervalFromScaled (672277233568202759/1000000000000000000:ℚ) (5603277970249,5607940322538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (143004119000610057/500000000000000000:ℚ) (1610686065064,1614914620510), powerIntervalFromScaled (764514982534702759/1000000000000000000:ℚ) (6759169552081,6762972157349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (112336148147860057/500000000000000000:ℚ) (1132648560451,1136196419583), powerIntervalFromScaled (744173710116702759/1000000000000000000:ℚ) (6498443301322,6502466508333)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515)⟩,⟨powerIntervalFromScaled (57686080372074271/125000000000000000:ℚ) (3236729743087,3241976662508), powerIntervalFromScaled (287613505921665701/500000000000000000:ℚ) (4463482126291,4468655125548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766)⟩,⟨powerIntervalFromScaled (75189470556436771/125000000000000000:ℚ) (4764136278726,4769211290544), powerIntervalFromScaled (352707464455615701/500000000000000000:ℚ) (6010683250018,6015078351805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (65819066198861771/125000000000000000:ℚ) (3923400728515,3928675280930), powerIntervalFromScaled (322083584000115701/500000000000000000:ℚ) (5264816735246,5269668893665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581)⟩,⟨powerIntervalFromScaled (94704140450307449/200000000000000000:ℚ) (3360561855299,3365828053438), powerIntervalFromScaled (2267160744710613/3906250000000000:ℚ) (4522077517025,4527233640790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (124674507374167449/200000000000000000:ℚ) (5018746018081,5023716670349), powerIntervalFromScaled (11255898637208077/15625000000000000:ℚ) (6197560365563,6201819452909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (106675217302787449/200000000000000000:ℚ) (3997786235104,4003052829146), powerIntervalFromScaled (5042729958105601/7812500000000000:ℚ) (5280349775414,5285193891852)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404)⟩,⟨powerIntervalFromScaled (100002149118718207/200000000000000000:ℚ) (3638282899171,3643568850358), powerIntervalFromScaled (552368491268457037/1000000000000000000:ℚ) (4207123607667,4212357256424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295)⟩,⟨powerIntervalFromScaled (130962511680898207/200000000000000000:ℚ) (5392212514251,5396996790576), powerIntervalFromScaled (702260397821657037/1000000000000000000:ℚ) (5971514599746,5975937161288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (111353213846038207/200000000000000000:ℚ) (4256071242230,4261295002406), powerIntervalFromScaled (612271104391557037/1000000000000000000:ℚ) (4888904404112,4893930653446)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237)⟩,⟨powerIntervalFromScaled (509378472355733409/1000000000000000000:ℚ) (3738139760304,3743425246267), powerIntervalFromScaled (536275177780451489/1000000000000000000:ℚ) (4029522739164,4034785330822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3493929673519,3510746589675)⟩,⟨powerIntervalFromScaled (666664430511933409/1000000000000000000:ℚ) (5535168028485,5539870993145), powerIntervalFromScaled (691160909475851489/1000000000000000000:ℚ) (5834338592670,5838854400944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237), powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557)⟩,⟨powerIntervalFromScaled (506184900799576779/1000000000000000000:ℚ) (3704001878907,3709287960031), powerIntervalFromScaled (532614686003416351/1000000000000000000:ℚ) (3989464237907,3994731821716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3493929673519,3510746589675), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (665961018257476779/1000000000000000000:ℚ) (5526650787228,5531358746217), powerIntervalFromScaled (690007081454616351/1000000000000000000:ℚ) (5820136321494,5824661521351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449)⟩,⟨powerIntervalFromScaled (251105816097020491/500000000000000000:ℚ) (3661667141219,3666953332416), powerIntervalFromScaled (105635444636749509/200000000000000000:ℚ) (3941072094667,3946344938414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3721997552537,3738832505305)⟩,⟨powerIntervalFromScaled (332241928654220491/500000000000000000:ℚ) (5508778070453,5513496448354), powerIntervalFromScaled (137616537655109509/200000000000000000:ℚ) (5796473528104,5801014265022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662)⟩,⟨powerIntervalFromScaled (276844436386370491/500000000000000000:ℚ) (4221801522740,4227032291603), powerIntervalFromScaled (116314048331489509/200000000000000000:ℚ) (4535461897970,4540614013603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945)⟩,⟨powerIntervalFromScaled (31091456080002709/62500000000000000:ℚ) (3611275368096,3616560773426), powerIntervalFromScaled (522967898478927123/1000000000000000000:ℚ) (3884500103064,3889778013426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3721997552537,3738832505305), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (41389844648440209/62500000000000000:ℚ) (5481633657520,5486367700017), powerIntervalFromScaled (685392770068427123/1000000000000000000:ℚ) (5763448509112,5768010698500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (34188269275583959/62500000000000000:ℚ) (4147747224673,4152991770518), powerIntervalFromScaled (574521884003227123/1000000000000000000:ℚ) (4455503082117,4460678294242)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5632746729765,5647529236987)⟩,⟨powerIntervalFromScaled (30746546470576627/62500000000000000:ℚ) (3552986337804,3558269573667), powerIntervalFromScaled (516992069110428227/1000000000000000000:ℚ) (3819921766050,3825204013117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3957922457709,3974708928161)⟩,⟨powerIntervalFromScaled (41201673400739127/62500000000000000:ℚ) (5445318608002,5450073305485), powerIntervalFromScaled (681942616671028227/1000000000000000000:ℚ) (5721176803750,5725766055633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5156552998831,5172171451119)⟩,⟨powerIntervalFromScaled (33717532632251627/62500000000000000:ℚ) (4064703526292,4069961261910), powerIntervalFromScaled (566621626427928227/1000000000000000000:ℚ) (4366413538171,4371612056273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5632746729765,5647529236987), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (242830527945258089/500000000000000000:ℚ) (3486980053508,3492259173456), powerIntervalFromScaled (510255365361585881/1000000000000000000:ℚ) (3747530581460,3752815825020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3957922457709,3974708928161), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (327728330654408089/500000000000000000:ℚ) (5399951318030,5404731330570), powerIntervalFromScaled (677737792567185881/1000000000000000000:ℚ) (5669791291138,5674412836321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5156552998831,5172171451119), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (265549132680058089/500000000000000000:ℚ) (3972906236467,3978175715400), powerIntervalFromScaled (557874738454985881/1000000000000000000:ℚ) (4268439455872,4273660589105)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (4047670603/5139494400:ℚ) (5927391818342,5941564125566)⟩,⟨powerIntervalFromScaled (478617580890931759/1000000000000000000:ℚ) (3413457098784,3418729520069), powerIntervalFromScaled (7855683122557079/15625000000000000:ℚ) (3667540414641,3672826632373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4201746399367,4218415315068)⟩,⟨powerIntervalFromScaled (650932461940731759/1000000000000000000:ℚ) (5345667637828,5350477221565), powerIntervalFromScaled (2628063148808801/3906250000000000:ℚ) (5609442353640,5614100971403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5493988612728,5509034372568)⟩,⟨powerIntervalFromScaled (521870556190731759/1000000000000000000:ℚ) (3872616073874,3877894898799), powerIntervalFromScaled (8566981208919579/15625000000000000:ℚ) (4161851598420,4167093665611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (4047670603/5139494400:ℚ) (5927391818342,5941564125566), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752)⟩,⟨powerIntervalFromScaled (235409977432595133/500000000000000000:ℚ) (3332639089665,3337901521681), powerIntervalFromScaled (98904680415255327/200000000000000000:ℚ) (3580185967940,3585470385674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4201746399367,4218415315068), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (322829877173445133/500000000000000000:ℚ) (5282621055900,5287463990919), powerIntervalFromScaled (133417588794755327/200000000000000000:ℚ) (5540298114390,5544998061798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5493988612728,5509034372568), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241)⟩,⟨powerIntervalFromScaled (255901353658145133/500000000000000000:ℚ) (3764119433188,3769404166035), powerIntervalFromScaled (107572744527535327/200000000000000000:ℚ) (4046946055695,4052206297275)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628)⟩,⟨powerIntervalFromScaled (111715776154343289/250000000000000000:ℚ) (3088190516419,3093405309171), powerIntervalFromScaled (491067542337129659/1000000000000000000:ℚ) (3543748521038,3549031287596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (156692360670818289/250000000000000000:ℚ) (5058689287149,5063641860434), powerIntervalFromScaled (666182195100829659/1000000000000000000:ℚ) (5529328454284,5534034845175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5667072336288,5681787302241), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (120761543555418289/250000000000000000:ℚ) (3459627260103,3464904150526), powerIntervalFromScaled (532138299584729659/1000000000000000000:ℚ) (3984260177602,3989528367687)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894)⟩,⟨powerIntervalFromScaled (39489411470795459/100000000000000000:ℚ) (2578576659266,2583599878739), powerIntervalFromScaled (477349823346074121/1000000000000000000:ℚ) (3400276092034,3405547073401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (58499881850635459/100000000000000000:ℚ) (4574518105898,4579658202120), powerIntervalFromScaled (657582504791374121/1000000000000000000:ℚ) (5425517773879,5430283587251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (212679801662462769/500000000000000000:ℚ) (2873829116727,2878979316093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (307948985320812769/500000000000000000:ℚ) (4931206215538,4936214888893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (2253032735017/10000000000000:ℚ) (1137291675699,1140847377050), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (153022063133985881/1000000000000000000:ℚ) (646826824780,649375097090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (122958809953314119/1000000000000000000:ℚ) (470130261433,472198701826), powerIntervalFromScaled (71728906291241793/200000000000000000:ℚ) (2240689825712,2245507649378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775)⟩,⟨powerIntervalFromScaled (3883762350227449/200000000000000000:ℚ) (31842245361,32106218669), powerIntervalFromScaled (5318606925700529/31250000000000000:ℚ) (755390759765,758197797174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (26245194079287449/200000000000000000:ℚ) (516941878172,519145513153), powerIntervalFromScaled (9587540572994279/31250000000000000:ℚ) (1784311130037,1788732546598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (6328743154236771/125000000000000000:ℚ) (128854310665,129661992003), powerIntervalFromScaled (107753030444665701/500000000000000000:ℚ) (1065876680381,1069308676940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (41288860454034299/500000000000000000:ℚ) (263033466333,264411133738), powerIntervalFromScaled (29341582020700729/125000000000000000:ℚ) (1207384974433,1211055812481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (23295205473149271/125000000000000000:ℚ) (862298626057,865338445931), powerIntervalFromScaled (188900552007165701/500000000000000000:ℚ) (2417393053415,2422326781250)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388)⟩,⟨powerIntervalFromScaled (113010456172904321/1000000000000000000:ℚ) (415689806350,417592514029), powerIntervalFromScaled (203256733271202759/1000000000000000000:ℚ) (978665691948,981937231812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191)⟩,⟨powerIntervalFromScaled (100394740748497241/1000000000000000000:ℚ) (349768110947,351456208413), powerIntervalFromScaled (183280146709495679/1000000000000000000:ℚ) (841579166798,844575440536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (274214350115704321/1000000000000000000:ℚ) (1514723556766,1518834142419), powerIntervalFromScaled (378990299271302759/1000000000000000000:ℚ) (2428500675295,2433441054235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893)⟩,⟨powerIntervalFromScaled (125403370968095661/1000000000000000000:ℚ) (483826423329,485935085352), powerIntervalFromScaled (219470948272933969/1000000000000000000:ℚ) (1094602451118,1098085008804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (89764579327866031/1000000000000000000:ℚ) (297083092248,298586902401), powerIntervalFromScaled (176374541346604339/1000000000000000000:ℚ) (795727359568,798624629884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (299927657740395661/1000000000000000000:ℚ) (1726298269499,1730658071067), powerIntervalFromScaled (409041185912833969/1000000000000000000:ℚ) (2714429237810,2719516600115)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714)⟩,⟨powerIntervalFromScaled (136119477484256299/1000000000000000000:ℚ) (545300624459,547583153469), powerIntervalFromScaled (23403336642473311/100000000000000000:ℚ) (1202141694654,1205804126845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459)⟩,⟨powerIntervalFromScaled (8080237410076689/100000000000000000:ℚ) (254825289012,256171626589), powerIntervalFromScaled (171161019658843701/1000000000000000000:ℚ) (761650480793,764471720317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (324355727695456299/1000000000000000000:ℚ) (1935171858940,1939741020630), powerIntervalFromScaled (43784003316063311/100000000000000000:ℚ) (2997652450235,3002842657616)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372)⟩,⟨powerIntervalFromScaled (33374232270764699/200000000000000000:ℚ) (733965180707,736723038650), powerIntervalFromScaled (22026040469785211/100000000000000000:ℚ) (1100350706944,1103843251185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162)⟩,⟨powerIntervalFromScaled (9738144042314789/100000000000000000:ℚ) (334560333463,336196492189), powerIntervalFromScaled (29185401018455301/200000000000000000:ℚ) (603547790714,605985816134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (73842488962924699/200000000000000000:ℚ) (2337648640625,2342532444723), powerIntervalFromScaled (43133569078475211/100000000000000000:ℚ) (2932915302557,2938085529125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372), powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977)⟩,⟨powerIntervalFromScaled (85693062604808537/500000000000000000:ℚ) (763112114796,765936659803), powerIntervalFromScaled (112921012556017029/500000000000000000:ℚ) (1141260862932,1144823246619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (47304945580882971/500000000000000000:ℚ) (320761815911,322349987975), powerIntervalFromScaled (72088237168241463/500000000000000000:ℚ) (593015636397,595426168577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (190463894204108537/500000000000000000:ℚ) (2446631956557,2451583035610), powerIntervalFromScaled (222143230863167029/500000000000000000:ℚ) (3062249970376,3067458113697)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841)⟩,⟨powerIntervalFromScaled (175471073645561121/1000000000000000000:ℚ) (789788533068,792672706643), powerIntervalFromScaled (230995086294097333/1000000000000000000:ℚ) (1179444185958,1183069849012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441)⟩,⟨powerIntervalFromScaled (92270843945902667/1000000000000000000:ℚ) (309259774256,310807293781), powerIntervalFromScaled (142859660877238879/1000000000000000000:ℚ) (585131495022,587521270369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (392311935434661121/1000000000000000000:ℚ) (2554018047766,2559028589841), powerIntervalFromScaled (456909398702797333/1000000000000000000:ℚ) (3189986530621,3195224417683)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841), powerIntervalFromScaled (66791136149/51394944000:ℚ) (17704374429073,17750826135893)⟩,⟨powerIntervalFromScaled (95362510306046769/500000000000000000:ℚ) (891906740265,895007548409), powerIntervalFromScaled (111067434041487959/500000000000000000:ℚ) (1114037063604,1117553211978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14479476138899,14504082051450)⟩,⟨powerIntervalFromScaled (51269770180662041/500000000000000000:ℚ) (360721318434,362446231392), powerIntervalFromScaled (65188764165753231/500000000000000000:ℚ) (512073666105,514263535755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177)⟩,⟨powerIntervalFromScaled (207482040322196769/500000000000000000:ℚ) (2771953668846,2777065218499), powerIntervalFromScaled (225910975305687959/500000000000000000:ℚ) (3138307230846,3143533986083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (66791136149/51394944000:ℚ) (17704374429073,17750826135893), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114)⟩,⟨powerIntervalFromScaled (192552264859459881/1000000000000000000:ℚ) (904398701339,907524814065), powerIntervalFromScaled (224276770683232663/1000000000000000000:ℚ) (1129741089106,1133284023588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14479476138899,14504082051450), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (101807092907467337/1000000000000000000:ℚ) (356968871791,358681226878), powerIntervalFromScaled (129937564157940119/1000000000000000000:ℚ) (509554938691,511737660279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (420527605000359881/1000000000000000000:ℚ) (2826332054175,2831464890925), powerIntervalFromScaled (457761876761732663/1000000000000000000:ℚ) (3198672100860,3203911740249)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114), powerIntervalFromScaled (896758377/685265920:ℚ) (17974613161115,18023026265502)⟩,⟨powerIntervalFromScaled (38854148839221453/200000000000000000:ℚ) (916196823547,919346607342), powerIntervalFromScaled (226309743114160869/1000000000000000000:ℚ) (1144710242931,1148278417701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14721941949145,14748083337516)⟩,⟨powerIntervalFromScaled (101184549684439131/1000000000000000000:ℚ) (353789200371,355490869969), powerIntervalFromScaled (25921455295858547/200000000000000000:ℚ) (507666660801,509844011769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576)⟩,⟨powerIntervalFromScaled (85201436305321453/200000000000000000:ℚ) (2880213502556,2885365949359), powerIntervalFromScaled (463618150021560869/1000000000000000000:ℚ) (3258539666564,3263790467828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (896758377/685265920:ℚ) (17974613161115,18023026265502), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010)⟩,⟨powerIntervalFromScaled (195880143313873317/1000000000000000000:ℚ) (927289566349,930461406547), powerIntervalFromScaled (114116723061395807/500000000000000000:ℚ) (1158931747909,1162523641446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14721941949145,14748083337516), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943)⟩,⟨powerIntervalFromScaled (50336123541954193/500000000000000000:ℚ) (351179308736,352872176876), powerIntervalFromScaled (129386977883126683/1000000000000000000:ℚ) (506408424471,508582191163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (431402517125273317/1000000000000000000:ℚ) (2933578156530,2938748598008), powerIntervalFromScaled (234695227448295807/500000000000000000:ℚ) (3317889311240,3323149618422)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18247069147062,18297478746553)⟩,⟨powerIntervalFromScaled (24672518770726483/125000000000000000:ℚ) (937666042535,940858342063), powerIntervalFromScaled (115023771982173523/500000000000000000:ℚ) (1172393444209,1176007557992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14966588766692,14994298126831)⟩,⟨powerIntervalFromScaled (50135259003926477/500000000000000000:ℚ) (349136982600,350822943830), powerIntervalFromScaled (16159622214161017/125000000000000000:ℚ) (505780525704,507952502049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027)⟩,⟨powerIntervalFromScaled (54589165234476483/125000000000000000:ℚ) (2986406593172,2991593474924), powerIntervalFromScaled (237539239655873523/500000000000000000:ℚ) (3376700840600,3381969063386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18247069147062,18297478746553), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012)⟩,⟨powerIntervalFromScaled (198770455897174001/1000000000000000000:ℚ) (947316009424,950527187517), powerIntervalFromScaled (115875852162922347/500000000000000000:ℚ) (1185083780957,1188718638139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14966588766692,14994298126831), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (49989845972577653/500000000000000000:ℚ) (347660809146,349341767417), powerIntervalFromScaled (129277582139825999/1000000000000000000:ℚ) (505783975199,507955961383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (441939308965274001/1000000000000000000:ℚ) (3038679812641,3043881640535), powerIntervalFromScaled (240340957267872347/500000000000000000:ℚ) (3434954472057,3440229085064)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012), powerIntervalFromScaled (68188362527/51394944000:ℚ) (18521745142855,18574186534245)⟩,⟨powerIntervalFromScaled (50012688694139327/250000000000000000:ℚ) (956229861203,959458352084), powerIntervalFromScaled (58336399563305251/250000000000000000:ℚ) (1196991808838,1200645952881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272)⟩,⟨powerIntervalFromScaled (24950023761019749/250000000000000000:ℚ) (346750195023,348428062594), powerIntervalFromScaled (32347273556585673/250000000000000000:ℚ) (506420507302,508594308435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796)⟩,⟨powerIntervalFromScaled (111770048655314327/250000000000000000:ℚ) (3090379227432,3095594566870), powerIntervalFromScaled (121550113777080251/250000000000000000:ℚ) (3492630824621,3497910366681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (68188362527/51394944000:ℚ) (18521745142855,18574186534245), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087)⟩,⟨powerIntervalFromScaled (201220744130784909/1000000000000000000:ℚ) (964398622387,967642873912), powerIntervalFromScaled (117414450039974281/500000000000000000:ℚ) (1208107173618,1211779166904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15213419561585,15242729601272), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451)⟩,⟨powerIntervalFromScaled (49866025091825719/500000000000000000:ℚ) (346405381900,348082078248), powerIntervalFromScaled (129611813996215091/1000000000000000000:ℚ) (507692587166,509870011942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (452135698047084909/1000000000000000000:ℚ) (3141486652277,3146714127449), powerIntervalFromScaled (245816899385074281/500000000000000000:ℚ) (3549710909414,3554993982828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087), powerIntervalFromScaled (22884701551/17131648000:ℚ) (18798643888939,18853152567361)⟩,⟨powerIntervalFromScaled (101140062140689109/500000000000000000:ℚ) (971813942308,975072414582), powerIntervalFromScaled (59050321839611213/250000000000000000:ℚ) (1218420110549,1222108532954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361)⟩,⟨powerIntervalFromScaled (24943969260388787/250000000000000000:ℚ) (346627459428,348304910161), powerIntervalFromScaled (64973019247610891/500000000000000000:ℚ) (509603416073,511786275408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725)⟩,⟨powerIntervalFromScaled (228552770679289109/500000000000000000:ℚ) (3191984294655,3197222587773), powerIntervalFromScaled (124245411598711213/250000000000000000:ℚ) (3606176120727,3611461390511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (22884701551/17131648000:ℚ) (18798643888939,18853152567361), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883)⟩,⟨powerIntervalFromScaled (50807149620529767/250000000000000000:ℚ) (978468090591,981739254560), powerIntervalFromScaled (118731220396568197/500000000000000000:ℚ) (1227921439596,1231624887044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15462437285578,15493380923361), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (49965946080831803/500000000000000000:ℚ) (347418375513,349098511281), powerIntervalFromScaled (32598015463495233/250000000000000000:ℚ) (512156934907,514347040566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (115497362380704767/250000000000000000:ℚ) (3241854745864,3247102596378), powerIntervalFromScaled (251121850961068197/500000000000000000:ℚ) (3662008227585,3667294420693)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883), powerIntervalFromScaled (69119846779/51394944000:ℚ) (19077768110448,19134379768468)⟩,⟨powerIntervalFromScaled (204065872860233217/1000000000000000000:ℚ) (984353953596,987636289607), powerIntervalFromScaled (238612044176442107/1000000000000000000:ℚ) (1236602561469,1240319644459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530)⟩,⟨powerIntervalFromScaled (100200409017357893/1000000000000000000:ℚ) (348780943844,350465699233), powerIntervalFromScaled (130950175346166783/1000000000000000000:ℚ) (515357825781,517556988979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657)⟩,⟨powerIntervalFromScaled (466787150299933217/1000000000000000000:ℚ) (3291080972635,3296337176432), powerIntervalFromScaled (507419672295342107/1000000000000000000:ℚ) (3717189365823,3722475270360)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (69119846779/51394944000:ℚ) (19077768110448,19134379768468), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19218165621954,19275842215937)⟩,⟨powerIntervalFromScaled (102395828178986927/500000000000000000:ℚ) (989465031768,992757028106), powerIntervalFromScaled (239649784326097131/1000000000000000000:ℚ) (1244455454418,1248184796521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15713644872390,15746255236530), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934)⟩,⟨powerIntervalFromScaled (100581738074202869/1000000000000000000:ℚ) (350718848618,352410161034), powerIntervalFromScaled (65810333723913073/500000000000000000:ℚ) (519211511845,521421541830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (235749187092486927/500000000000000000:ℚ) (3339646309209,3344909717802), powerIntervalFromScaled (512509267398797131/1000000000000000000:ℚ) (3771702030589,3776986495008)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19218165621954,19275842215937), powerIntervalFromScaled (13917117781/10278988800:ℚ) (19359120517403,19417871044120)⟩,⟨powerIntervalFromScaled (51351415169187467/250000000000000000:ℚ) (993795437876,997095589281), powerIntervalFromScaled (240575351024106491/1000000000000000000:ℚ) (1251472671753,1255212908093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373)⟩,⟨powerIntervalFromScaled (101076186850593509/1000000000000000000:ℚ) (353236646482,354936454999), powerIntervalFromScaled (33100955973012533/250000000000000000:ℚ) (523724155300,525946857895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (119030713588137467/250000000000000000:ℚ) (3387534449897,3392803969596), powerIntervalFromScaled (517512199997506491/1000000000000000000:ℚ) (3825529069278,3830811001559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (13917117781/10278988800:ℚ) (19359120517403,19417871044120), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (102953800111410057/500000000000000000:ℚ) (997339896120,1000646702279), powerIntervalFromScaled (241388436958428603/1000000000000000000:ℚ) (1257647340090,1261397115795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15967045237940,16001355665373), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (101684059976271397/1000000000000000000:ℚ) (356339765703,358050009888), powerIntervalFromScaled (66649963861739943/500000000000000000:ℚ) (528902653668,531139829794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (240330163301910057/500000000000000000:ℚ) (3434729442069,3440004033137), powerIntervalFromScaled (522428185679828603/1000000000000000000:ℚ) (3878653674867,3883932041687)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (23350443677/17131648000:ℚ) (19642703804891,19703629285047)⟩,⟨powerIntervalFromScaled (206297192054089831/1000000000000000000:ℚ) (1000093742092,1003405706110), powerIntervalFromScaled (242088737666201391/1000000000000000000:ℚ) (1262973158289,1266731126926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899)⟩,⟨powerIntervalFromScaled (102405659248598609/1000000000000000000:ℚ) (360034502633,361757121327), powerIntervalFromScaled (134309259351410169/1000000000000000000:ℚ) (534754634400,537008078560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395)⟩,⟨powerIntervalFromScaled (485110529313289831/1000000000000000000:ℚ) (3481215679529,3486494355329), powerIntervalFromScaled (527256942801001391/1000000000000000000:ℚ) (3931059379623,3936333205514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (23350443677/17131648000:ℚ) (19642703804891,19703629285047), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19785332867010,19847359416563)⟩,⟨powerIntervalFromScaled (206574155828975209/1000000000000000000:ℚ) (1002052923568,1005368550422), powerIntervalFromScaled (6066898786937987/25000000000000000:ℚ) (1267444397062,1271209219050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16222641280593,16258685315899), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899)⟩,⟨powerIntervalFromScaled (2581032092222013/25000000000000000:ℚ) (364328015574,366064945627), powerIntervalFromScaled (135432096600824791/1000000000000000000:ℚ) (541288447878,543559946603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (489473203378675209/1000000000000000000:ℚ) (3526977896283,3532259722411), powerIntervalFromScaled (13299954810692987/25000000000000000:ℚ) (3982730049146,3987998415635)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19785332867010,19847359416563), powerIntervalFromScaled (70517073157/51394944000:ℚ) (19928520653245,19991657366351)⟩,⟨powerIntervalFromScaled (6460569179903787/31250000000000000:ℚ) (1003214002141,1006531797117), powerIntervalFromScaled (24314977946288169/100000000000000000:ℚ) (1271055899267,1274826240268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775)⟩,⟨powerIntervalFromScaled (10419122959471831/100000000000000000:ℚ) (369228316134,370981491090), powerIntervalFromScaled (133465541759159/976562500000000:ℚ) (548513158911,550804489170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581)⟩,⟨powerIntervalFromScaled (15429627880372537/31250000000000000:ℚ) (3572001160661,3577285254066), powerIntervalFromScaled (53665165828588169/100000000000000000:ℚ) (4033649876762,4038911921505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (70517073157/51394944000:ℚ) (19928520653245,19991657366351), powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386)⟩,⟨powerIntervalFromScaled (103394545274917077/500000000000000000:ℚ) (1003574155683,1006892622794), powerIntervalFromScaled (60877481345016017/250000000000000000:ℚ) (1273803080846,1277577610142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16480435881384,16518247275775), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (26313947648133983/250000000000000000:ℚ) (374744258241,376515606974), powerIntervalFromScaled (69009693318132923/500000000000000000:ℚ) (556438536829,558751464395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (248967470745367077/500000000000000000:ℚ) (3616270869765,3621556397859), powerIntervalFromScaled (135304266677166017/250000000000000000:ℚ) (4083803378212,4089058294116)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386), powerIntervalFromScaled (70982815283/51394944000:ℚ) (20216573728228,20281958147691)⟩,⟨powerIntervalFromScaled (25840814171903971/125000000000000000:ℚ) (1003131181642,1006448822029), powerIntervalFromScaled (243756095624035531/1000000000000000000:ℚ) (1275681932437,1279459321283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570)⟩,⟨powerIntervalFromScaled (106435257688064469/1000000000000000000:ℚ) (380885524986,382676970260), powerIntervalFromScaled (17435547823546029/125000000000000000:ℚ) (565075044268,567411322041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318)⟩,⟨powerIntervalFromScaled (62754187439141471/125000000000000000:ℚ) (3659772744246,3665058924000), powerIntervalFromScaled (545694146586735531/1000000000000000000:ℚ) (4133175386641,4138422420970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (70982815283/51394944000:ℚ) (20216573728228,20281958147691), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20361439679814,20427961690342)⟩,⟨powerIntervalFromScaled (51637552952676909/250000000000000000:ℚ) (1001883501184,1005198811508), powerIntervalFromScaled (243887999177726737/1000000000000000000:ℚ) (1276689021629,1280467941592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16740431904256,16780044614570), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410)⟩,⟨powerIntervalFromScaled (107729919315473263/1000000000000000000:ℚ) (387662613444,389476070429), powerIntervalFromScaled (35265992646623091/250000000000000000:ℚ) (574433824774,576795191064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (126510879187976909/250000000000000000:ℚ) (3702492823364,3707778920401), powerIntervalFromScaled (550082629319126737/1000000000000000000:ℚ) (4181751047858,4186989501332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20361439679814,20427961690342), powerIntervalFromScaled (23816185803/17131648000:ℚ) (20506865681203,20574534473470)⟩,⟨powerIntervalFromScaled (103129958899618249/500000000000000000:ℚ) (999830164194,1003141635012), powerIntervalFromScaled (243905347564190491/1000000000000000000:ℚ) (1276821495886,1280600617170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984)⟩,⟨powerIntervalFromScaled (109140061384409509/1000000000000000000:ℚ) (395086817710,396924192414), powerIntervalFromScaled (71379208124431751/500000000000000000:ℚ) (584526689331,586914866096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500)⟩,⟨powerIntervalFromScaled (254982373005418249/500000000000000000:ℚ) (3744417460340,3749702788007), powerIntervalFromScaled (554382248767190491/1000000000000000000:ℚ) (4229515815866,4234745041753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (23816185803/17131648000:ℚ) (20506865681203,20574534473470), powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271)⟩,⟨powerIntervalFromScaled (12865960350416933/62500000000000000:ℚ) (996970855154,1000276969281), powerIntervalFromScaled (6095196369991873/25000000000000000:ℚ) (1276077086131,1279855075881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17002632196274,17044080383984), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (2766649183178127/25000000000000000:ℚ) (403170210327,405033397968), powerIntervalFromScaled (9035498930389317/62500000000000000:ℚ) (595366101946,597782792981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (32112308896398183/62500000000000000:ℚ) (3785533317969,3790817236408), powerIntervalFromScaled (13964818530176873/25000000000000000:ℚ) (4276455448624,4281674851815)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271), powerIntervalFromScaled (14382859907/10278988800:ℚ) (20799399149306,20869389173010)⟩,⟨powerIntervalFromScaled (25667036472382947/125000000000000000:ℚ) (993305899923,996605130787), powerIntervalFromScaled (121797618674739859/500000000000000000:ℚ) (1274454111016,1278229631610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087)⟩,⟨powerIntervalFromScaled (56153959071410141/500000000000000000:ℚ) (411925622328,413816505637), powerIntervalFromScaled (18311616443029553/125000000000000000:ℚ) (606965164405,609412053490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384)⟩,⟨powerIntervalFromScaled (64692482875745447/125000000000000000:ℚ) (3825827364484,3831109279688), powerIntervalFromScaled (281356922643439859/500000000000000000:ℚ) (4322556004070,4327765040150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (14382859907/10278988800:ℚ) (20799399149306,20869389173010), powerIntervalFromScaled (12024528433/8565824000:ℚ) (20946507271787,21017671793025)⟩,⟨powerIntervalFromScaled (102351217551347933/500000000000000000:ℚ) (988836273447,992127083437), powerIntervalFromScaled (243267214082910239/1000000000000000000:ℚ) (1271951481863,1275723189188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17267039587851,17310357618087), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776)⟩,⟨powerIntervalFromScaled (114066192441989761/1000000000000000000:ℚ) (421366622103,423287069553), powerIntervalFromScaled (74266760521402067/500000000000000000:ℚ) (619337600316,621816349318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (260596633714197933/500000000000000000:ℚ) (3865286869666,3870566232531), powerIntervalFromScaled (566745301981710239/1000000000000000000:ℚ) (4367803836333,4373002010637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (12024528433/8565824000:ℚ) (20946507271787,21017671793025), powerIntervalFromScaled (72380041661/51394944000:ℚ) (21094176755615,21166525060736)⟩,⟨powerIntervalFromScaled (1274709603524563/6250000000000000:ℚ) (983563608444,986844447238), powerIntervalFromScaled (60705876557803127/250000000000000000:ℚ) (1268568708325,1272335250043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537)⟩,⟨powerIntervalFromScaled (28985266622171873/250000000000000000:ℚ) (431507493298,433459357262), powerIntervalFromScaled (58863284381707/390625000000000:ℚ) (632497738573,635009985507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950)⟩,⟨powerIntervalFromScaled (3279730732274563/6250000000000000:ℚ) (3903899401171,3909175706532), powerIntervalFromScaled (142671713638153127/250000000000000000:ℚ) (4412185592187,4417372458856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (72380041661/51394944000:ℚ) (21094176755615,21166525060736), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21242407926504,21315949325645)⟩,⟨powerIntervalFromScaled (5077233482768559/25000000000000000:ℚ) (977490205085,980759507990), powerIntervalFromScaled (121131918672867961/500000000000000000:ℚ) (1264305904765,1268065918565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17533656892959,17578879333537), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (58966407120982039/500000000000000000:ℚ) (442363211951,444348326793), powerIntervalFromScaled (3824066173871441/25000000000000000:ℚ) (646460496342,649007853384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (13205764396426059/25000000000000000:ℚ) (3941652821086,3946925606748), powerIntervalFromScaled (287269124252567961/500000000000000000:ℚ) (4455688207694,4460863368710)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21242407926504,21315949325645), powerIntervalFromScaled (1461573097/1027898880:ℚ) (21540556628042,21616512240529)⟩,⟨powerIntervalFromScaled (186134713554590071/1000000000000000000:ℚ) (860767387675,863804014071), powerIntervalFromScaled (128322331837867129/500000000000000000:ℚ) (1375256556549,1379179940609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939)⟩,⟨powerIntervalFromScaled (53209436891632871/500000000000000000:ℚ) (380800002235,382591168632), powerIntervalFromScaled (171326565294709929/1000000000000000000:ℚ) (762725300280,765548970899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760)⟩,⟨powerIntervalFromScaled (515639134144290071/1000000000000000000:ℚ) (3805348487579,3810631497452), powerIntervalFromScaled (298909347599417129/500000000000000000:ℚ) (4721483037413,4726573649513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1461573097/1027898880:ℚ) (21540556628042,21616512240529), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608)⟩,⟨powerIntervalFromScaled (183482681906493181/1000000000000000000:ℚ) (842936107042,845935254932), powerIntervalFromScaled (255057507021162883/1000000000000000000:ℚ) (1362867884047,1366773684583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (110876537500737117/1000000000000000000:ℚ) (404289728782,406156472902), powerIntervalFromScaled (176799725480606819/1000000000000000000:ℚ) (798527088756,801430511091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (521789536221693181/1000000000000000000:ℚ) (3871739095502,3877017985843), powerIntervalFromScaled (605234630152562883/1000000000000000000:ℚ) (4807162478937,4812221198728)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608), powerIntervalFromScaled (37005069551/25697472000:ℚ) (22143608512677,22224505314508)⟩,⟨powerIntervalFromScaled (180364315949528271/1000000000000000000:ℚ) (822120176193,825074884795), powerIntervalFromScaled (63250578203382311/250000000000000000:ℚ) (1346878394458,1350761261158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564)⟩,⟨powerIntervalFromScaled (28951460145217689/250000000000000000:ℚ) (430773545172,432723146979), powerIntervalFromScaled (182742595731271729/1000000000000000000:ℚ) (837981031958,840969669186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017)⟩,⟨powerIntervalFromScaled (527575159721428271/1000000000000000000:ℚ) (3934520696008,3939794186516), powerIntervalFromScaled (153071542941107311/250000000000000000:ℚ) (4889079904627,4894106082124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (37005069551/25697472000:ℚ) (22143608512677,22224505314508), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22448516832742,22531940986714)⟩,⟨powerIntervalFromScaled (176777666850856541/1000000000000000000:ℚ) (798381762262,801284865610), powerIntervalFromScaled (125238482585270263/500000000000000000:ℚ) (1327312554146,1331166985719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (60604439877029737/500000000000000000:ℚ) (460402200101,462441723939), powerIntervalFromScaled (189157106588343459/1000000000000000000:ℚ) (881231349341,884310333313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (532994216700056541/1000000000000000000:ℚ) (3993611771741,3998878865380), powerIntervalFromScaled (309485687980370263/500000000000000000:ℚ) (4967142335634,4972135668534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22448516832742,22531940986714), powerIntervalFromScaled (12490270559/8565824000:ℚ) (22755683473873,22841673067733)⟩,⟨powerIntervalFromScaled (172720815962298077/1000000000000000000:ℚ) (771796476537,774640578397), powerIntervalFromScaled (247479381151053797/1000000000000000000:ℚ) (1304205153225,1308025468050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863)⟩,⟨powerIntervalFromScaled (127087719035946203/1000000000000000000:ℚ) (493334998824,495471255401), powerIntervalFromScaled (196045158627501923/1000000000000000000:ℚ) (928429300937,931603396487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898)⟩,⟨powerIntervalFromScaled (538044948307698077/1000000000000000000:ℚ) (4048935258491,4054195224907), powerIntervalFromScaled (625288330467553797/1000000000000000000:ℚ) (5041261059195,5046221576661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (12490270559/8565824000:ℚ) (22755683473873,22841673067733), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248)⟩,⟨powerIntervalFromScaled (16819187385312663/100000000000000000:ℚ) (742454240819,745231690462), powerIntervalFromScaled (122003754843608497/500000000000000000:ℚ) (1277601705174,1281382011740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (66722195395491503/500000000000000000:ℚ) (529738990469,531978497229), powerIntervalFromScaled (20340862342187337/100000000000000000:ℚ) (979732691118,983006259729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (54272562383692663/100000000000000000:ℚ) (4100418485285,4105670843969), powerIntervalFromScaled (315617576879558497/500000000000000000:ℚ) (5111351567417,5116279613627)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248), powerIntervalFromScaled (6361570811/4282912000:ℚ) (23690758615304,23784674912325)⟩,⟨powerIntervalFromScaled (31635302785404879/250000000000000000:ℚ) (490243447069,492370760950), powerIntervalFromScaled (135861544436948209/500000000000000000:ℚ) (1494691492344,1498776367032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (55754486772851791/500000000000000000:ℚ) (407658003493,409535421047), powerIntervalFromScaled (61974278176545121/250000000000000000:ℚ) (1307417651108,1311242744002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402)⟩,⟨powerIntervalFromScaled (127596692892504879/250000000000000000:ℚ) (3748938474839,3754223679144), powerIntervalFromScaled (339050631890798209/500000000000000000:ℚ) (5674227371744,5678846155336)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (6361570811/4282912000:ℚ) (23690758615304,23784674912325), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (56847930765087231/500000000000000000:ℚ) (419372553603,421286782315), powerIntervalFromScaled (262851584995171391/1000000000000000000:ℚ) (1424042012152,1428033091814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (133213978784112769/500000000000000000:ℚ) (1452393474023,1456422785153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (258236123356937231/500000000000000000:ℚ) (3814320373400,3819602923121), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T28Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T28Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T28Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T28Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T28Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T28Pack4Fast.wy smallRowParametersB8T28Pack4Fast.wz smallRowParametersB8T28Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7097266273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5730026273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-40099/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7633753273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5247217273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-98767/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7862156273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4910596273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-186391/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T26Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T27Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T28Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
