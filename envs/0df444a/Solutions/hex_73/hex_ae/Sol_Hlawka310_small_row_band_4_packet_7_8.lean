-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_7_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:39:38.392319+00:00
-- url     : https://prove2.me/submissions/39a807a6-0fe3-4adc-b7aa-d689ab73dfe9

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

def smallRowParametersB4T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6117992273129/8000000000000:ℚ),(4389120273129/8000000000000:ℚ),(94609/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (89538841474573547/200000000000000000:ℚ) (3075308627094,3080684883605), powerIntervalFromScaled (436528346069359753/500000000000000000:ℚ) (8193928813061,8196346829086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (82885193758573547/200000000000000000:ℚ) (2745894576083,2751156623597), powerIntervalFromScaled (431900271951309753/500000000000000000:ℚ) (8066778699793,8069346125027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (65411377241693547/200000000000000000:ℚ) (1940044780524,1944763038822), powerIntervalFromScaled (415413024866709753/500000000000000000:ℚ) (7619000541921,7622070202057)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (2071358941/6424368000:ℚ) (877230350799,887216070262)⟩,⟨powerIntervalFromScaled (391559161954386957/500000000000000000:ℚ) (6985765691745,6989478524320), powerIntervalFromScaled (418343062635088939/500000000000000000:ℚ) (7697981284219,7700965123380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1221508187911,1233511992088)⟩,⟨powerIntervalFromScaled (374244365863086957/500000000000000000:ℚ) (6537223527093,6541340945723), powerIntervalFromScaled (401820985159638939/500000000000000000:ℚ) (7256034572069,7259482857940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (877230350799,887216070262), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067)⟩,⟨powerIntervalFromScaled (795920961653886107/1000000000000000000:ℚ) (7153976115216,7157526079882), powerIntervalFromScaled (849292492861336511/1000000000000000000:ℚ) (7868763344467,7871557527431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1221508187911,1233511992088), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (760348796324586107/1000000000000000000:ℚ) (6689773237258,6693758015712), powerIntervalFromScaled (814864709150136511/1000000000000000000:ℚ) (7405198117253,7408493981470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (658643585183286107/1000000000000000000:ℚ) (5418857040706,5423777262536), powerIntervalFromScaled (720706655561036511/1000000000000000000:ℚ) (6184300118043,6188703991412)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067), powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207)⟩,⟨powerIntervalFromScaled (402043651850925717/500000000000000000:ℚ) (7261935143604,7265377485609), powerIntervalFromScaled (857298603283414249/1000000000000000000:ℚ) (7977842194089,7980512365523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889)⟩,⟨powerIntervalFromScaled (384001266566825717/500000000000000000:ℚ) (6788812256634,6792708158131), powerIntervalFromScaled (821904098874214249/1000000000000000000:ℚ) (7499251931633,7502449396340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (329516050906425717/500000000000000000:ℚ) (5423547793642,5428465317040), powerIntervalFromScaled (720505810043014249/1000000000000000000:ℚ) (6181771508551,6186177328718)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1421021162105,1433976183702)⟩,⟨powerIntervalFromScaled (102528819043924689/125000000000000000:ℚ) (7476857310213,7480078363419), powerIntervalFromScaled (848142187877560039/1000000000000000000:ℚ) (7853130407191,7855942180637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1781391144450,1795742782424)⟩,⟨powerIntervalFromScaled (98006736559899689/125000000000000000:ℚ) (6998014654350,7001715827621), powerIntervalFromScaled (812209859307360039/1000000000000000000:ℚ) (7369824774814,7373157190555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1421021162105,1433976183702), powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679)⟩,⟨powerIntervalFromScaled (41041062642513109/50000000000000000:ℚ) (7484759353837,7487972095051), powerIntervalFromScaled (212175634697636227/250000000000000000:ℚ) (7860744481805,7863547693494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1781391144450,1795742782424), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (39233194080408109/50000000000000000:ℚ) (7006004636844,7009698187665), powerIntervalFromScaled (203166385139011227/250000000000000000:ℚ) (7375892457447,7379218621226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1678016709680,1692005926588)⟩,⟨powerIntervalFromScaled (51265927805743091/62500000000000000:ℚ) (7477182229107,7480402940781), powerIntervalFromScaled (424053857513152453/500000000000000000:ℚ) (7852662065199,7855474364922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809)⟩,⟨powerIntervalFromScaled (49014315560611841/62500000000000000:ℚ) (7000308655912,7004007642084), powerIntervalFromScaled (406038613299552453/500000000000000000:ℚ) (7368058985653,7371393219422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1678016709680,1692005926588), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924)⟩,⟨powerIntervalFromScaled (409265829961312809/500000000000000000:ℚ) (7454145350563,7457390225148), powerIntervalFromScaled (10579476135698367/12500000000000000:ℚ) (7828903671203,7831742614033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (391375392958712809/500000000000000000:ℚ) (6980955558446,6984672960909), powerIntervalFromScaled (10130581035390867/12500000000000000:ℚ) (7346359298164,7349715822412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968)⟩,⟨powerIntervalFromScaled (815652247281211193/1000000000000000000:ℚ) (7415701681059,7418986643670), powerIntervalFromScaled (168690858068509861/200000000000000000:ℚ) (7789523195313,7792406065028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261)⟩,⟨powerIntervalFromScaled (780230656851911193/1000000000000000000:ℚ) (6948001947065,6951750525167), powerIntervalFromScaled (161555014504309861/200000000000000000:ℚ) (7310855934500,7314248724054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3583866644339,3601012453672)⟩,⟨powerIntervalFromScaled (652839698510811193/1000000000000000000:ℚ) (5348937985667,5353897714091), powerIntervalFromScaled (136851754948829861/200000000000000000:ℚ) (5730869918755,5735597800413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479)⟩,⟨powerIntervalFromScaled (811617378044283643/1000000000000000000:ℚ) (7361937892419,7365278423521), powerIntervalFromScaled (839397192064700251/1000000000000000000:ℚ) (7734608073735,7737551706296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (776670406612783643/1000000000000000000:ℚ) (6901532267429,6905324414687), powerIntervalFromScaled (804064965772000251/1000000000000000000:ℚ) (7261639134452,7265081774806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3583866644339,3601012453672), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (645553939637083643/1000000000000000000:ℚ) (5261577404601,5266584591088), powerIntervalFromScaled (676808544465400251/1000000000000000000:ℚ) (5639547506915,5644334350111)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355)⟩,⟨powerIntervalFromScaled (197589364580050363/250000000000000000:ℚ) (7080722169115,7084343788750), powerIntervalFromScaled (421639323655312091/500000000000000000:ℚ) (7787143206085,7790028721131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (189177359570325363/250000000000000000:ℚ) (6642842991941,6646869129495), powerIntervalFromScaled (404204530731512091/500000000000000000:ℚ) (7319276765627,7322660976663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508)⟩,⟨powerIntervalFromScaled (154525740201225363/250000000000000000:ℚ) (4936574493189,4941739086241), powerIntervalFromScaled (338699035886012091/500000000000000000:ℚ) (5646756698878,5651538966646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355), powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168)⟩,⟨powerIntervalFromScaled (775347840582711359/1000000000000000000:ℚ) (6884294971963,6888103163036), powerIntervalFromScaled (828288900195850551/1000000000000000000:ℚ) (7584885988350,7587992343664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (743470896573911359/1000000000000000000:ℚ) (6473020023018,6477191697541), powerIntervalFromScaled (794695532367650551/1000000000000000000:ℚ) (7137820430307,7141386293820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (597324200000511359/1000000000000000000:ℚ) (4694997822895,4700258995295), powerIntervalFromScaled (656133294254150551/1000000000000000000:ℚ) (5388580239553,5393517733753)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924)⟩,⟨powerIntervalFromScaled (316300721432998207/500000000000000000:ℚ) (5107405676571,5112491354216), powerIntervalFromScaled (419397079177460807/500000000000000000:ℚ) (7726456239280,7729408842661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (306327821885698207/500000000000000000:ℚ) (4872870477224,4878062273633), powerIntervalFromScaled (403475607488210807/500000000000000000:ℚ) (7299917825292,7303321736347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661)⟩,⟨powerIntervalFromScaled (217941627846148207/500000000000000000:ℚ) (2957001749117,2962343315470), powerIntervalFromScaled (330391741232960807/500000000000000000:ℚ) (5444709114510,5449614389931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (346167906685712769/500000000000000000:ℚ) (5830401713628,5835062881139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (247639860822312769/500000000000000000:ℚ) (3566624138924,3572074999208)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (655262306497550551/1000000000000000000:ℚ) (5378087824717,5383031245962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (830074759557450551/1000000000000000000:ℚ) (7608893601561,7611974156793)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824)⟩,⟨powerIntervalFromScaled (294846225492188077/1000000000000000000:ℚ) (1666261026015,1670689867754), powerIntervalFromScaled (433404699868559753/500000000000000000:ℚ) (8108041339947,8110560601793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (129697719696388077/1000000000000000000:ℚ) (499361139837,501582910847), powerIntervalFromScaled (318073125730909753/500000000000000000:ℚ) (5149453788637,5154518733661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (468315558816488077/1000000000000000000:ℚ) (3285372783357,3290794174596), powerIntervalFromScaled (505816513904309753/500000000000000000:ℚ) (10170897525740,10171153202559)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824), powerIntervalFromScaled (978180511/642436800:ℚ) (24588927962181,24692523773123)⟩,⟨powerIntervalFromScaled (75832913246458827/125000000000000000:ℚ) (4803097822960,4808317998668), powerIntervalFromScaled (931044791189056177/1000000000000000000:ℚ) (9004733067912,9006131501195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578)⟩,⟨powerIntervalFromScaled (47235015834058827/125000000000000000:ℚ) (2398037365437,2403114930415), powerIntervalFromScaled (664696340734556177/1000000000000000000:ℚ) (5492081506483,5496958922534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (93781252484258827/125000000000000000:ℚ) (6559807116218,6563905227994), powerIntervalFromScaled (1057499818463656177/1000000000000000000:ℚ) (10853591327672,10854910244419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24588927962181,24692523773123), powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804)⟩,⟨powerIntervalFromScaled (144383462000613547/200000000000000000:ℚ) (6199549016309,6203941116998), powerIntervalFromScaled (213887434626492027/200000000000000000:ℚ) (11033565292343,11035175300830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (91570236880413547/200000000000000000:ℚ) (3178222624354,3183623562728), powerIntervalFromScaled (153004680756992027/200000000000000000:ℚ) (6750207366625,6754138167924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (169448286113513547/200000000000000000:ℚ) (7840895800462,7843721308408), powerIntervalFromScaled (235048761798812027/200000000000000000:ℚ) (12669096188898,12673543285682)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804), powerIntervalFromScaled (10406976421/6424368000:ℚ) (28074853792620,28210607908414)⟩,⟨powerIntervalFromScaled (895955780171016793/1000000000000000000:ℚ) (8511195826402,8513228400927), powerIntervalFromScaled (21716711818070657/20000000000000000:ℚ) (11282322897829,11284342416233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300)⟩,⟨powerIntervalFromScaled (594272750673116793/1000000000000000000:ℚ) (4659847592593,4665121305685), powerIntervalFromScaled (15229818343842657/20000000000000000:ℚ) (6704522789183,6708494468229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1000775276153716793/1000000000000000000:ℚ) (10011360744788,10011377607579), powerIntervalFromScaled (23609127453716657/20000000000000000:ℚ) (12751507819231,12756106538807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (28074853792620,28210607908414), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264)⟩,⟨powerIntervalFromScaled (478336551627425307/500000000000000000:ℚ) (9370754825005,9371656984966), powerIntervalFromScaled (1152955556652358931/1000000000000000000:ℚ) (12318635296613,12322446569155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (317650566934225307/500000000000000000:ℚ) (5139419135752,5144489074890), powerIntervalFromScaled (808078181215458931/1000000000000000000:ℚ) (7314881529856,7318270220222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (525196672582575307/500000000000000000:ℚ) (10746897494079,10748045932059), powerIntervalFromScaled (1235812572723058931/1000000000000000000:ℚ) (13637076121894,13643353072459)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30535985396592,30695691087392)⟩,⟨powerIntervalFromScaled (254381765331157193/250000000000000000:ℚ) (10257835278699,10258222663298), powerIntervalFromScaled (1220256761472736307/1000000000000000000:ℚ) (13386316647254,13392109462021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872)⟩,⟨powerIntervalFromScaled (168969111095107193/250000000000000000:ℚ) (5628155059127,5632949104902), powerIntervalFromScaled (854242716220736307/1000000000000000000:ℚ) (7936150991552,7938868823809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (274895059221682193/250000000000000000:ℚ) (11492175238796,11494546565802), powerIntervalFromScaled (1290769566215936307/1000000000000000000:ℚ) (14534706279070,14542771585150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30535985396592,30695691087392), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077)⟩,⟨powerIntervalFromScaled (134813932560798093/125000000000000000:ℚ) (11171001152797,11172836392694), powerIntervalFromScaled (643865956241992407/500000000000000000:ℚ) (14484618698847,14492581995648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (89498812789448093/125000000000000000:ℚ) (6125011609934,6129460725992), powerIntervalFromScaled (449987550159492407/500000000000000000:ℚ) (8567278290456,8569240892720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (143540929318685593/125000000000000000:ℚ) (12246254888041,12249936676761), powerIntervalFromScaled (672658789918492407/500000000000000000:ℚ) (15443414820226,15453374521945)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555)⟩,⟨powerIntervalFromScaled (71226275802505929/62500000000000000:ℚ) (12110451141591,12113891704709), powerIntervalFromScaled (677687041129411971/500000000000000000:ℚ) (15612845051415,15623166902994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (47227217025037179/62500000000000000:ℚ) (6629014108294,6633052339646), powerIntervalFromScaled (472633158565111971/500000000000000000:ℚ) (9207270529076,9208397014263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (74789173563905929/62500000000000000:ℚ) (13008241323254,13013317438170), powerIntervalFromScaled (699723628502111971/500000000000000000:ℚ) (16362260240295,16374216323268)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555), powerIntervalFromScaled (907578671/513949440:ℚ) (33767795677250,33960365065572)⟩,⟨powerIntervalFromScaled (617774117962232757/500000000000000000:ℚ) (13632802690162,13639071332342), powerIntervalFromScaled (1355762251919607253/1000000000000000000:ℚ) (15619396622805,15629732533170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458)⟩,⟨powerIntervalFromScaled (414751880938882757/500000000000000000:ℚ) (7601214954494,7604303773889), powerIntervalFromScaled (934250298308207253/1000000000000000000:ℚ) (9050259319103,9051597205864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (639585178081782757/500000000000000000:ℚ) (14343743803647,14351421575359), powerIntervalFromScaled (1392858926546607253/1000000000000000000:ℚ) (16249525417785,16261232343181)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33767795677250,33960365065572), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147)⟩,⟨powerIntervalFromScaled (633435363122198461/500000000000000000:ℚ) (14142128091423,14149400811691), powerIntervalFromScaled (1389012468163356797/1000000000000000000:ℚ) (16183822063651,16195384312521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (424786283226148461/500000000000000000:ℚ) (7872571114329,7875361005755), powerIntervalFromScaled (955943513558256797/1000000000000000000:ℚ) (9360270796914,9361187469946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (651792276864398461/500000000000000000:ℚ) (14746614417871,14755114128493), powerIntervalFromScaled (1418985415109856797/1000000000000000000:ℚ) (16698034026020,16710739020913)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35109100121363,35315746310502)⟩,⟨powerIntervalFromScaled (1298222510488791253/1000000000000000000:ℚ) (14657829421407,14666146571041), powerIntervalFromScaled (17778743682132887/12500000000000000:ℚ) (16755202703335,16768036213306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051)⟩,⟨powerIntervalFromScaled (869521076819491253/1000000000000000000:ℚ) (8145285941345,8147761462993), powerIntervalFromScaled (12219005949069137/12500000000000000:ℚ) (9671899622303,9672377575210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1327883572624991253/1000000000000000000:ℚ) (15151084430828,15160425803431), powerIntervalFromScaled (18062514951709137/12500000000000000:ℚ) (17148475289944,17162200683756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35109100121363,35315746310502), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954)⟩,⟨powerIntervalFromScaled (41550091767027073/31250000000000000:ℚ) (15179835523058,15189237339995), powerIntervalFromScaled (727811299076175611/500000000000000000:ℚ) (17333466898817,17347616482752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (13896068935508849/15625000000000000:ℚ) (8419257105807,8421403204841), powerIntervalFromScaled (499490102055475611/500000000000000000:ℚ) (9985040205724,9985062348544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (21126038985102599/15625000000000000:ℚ) (15557054632635,15567256931281), powerIntervalFromScaled (735452624666375611/500000000000000000:ℚ) (17600745731814,17615513369057)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36478271783782,36699536814157)⟩,⟨powerIntervalFromScaled (1361011366952733199/1000000000000000000:ℚ) (15708077400233,15718604008765), powerIntervalFromScaled (148898106243569619/100000000000000000:ℚ) (17918545079585,17934055440185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962)⟩,⟨powerIntervalFromScaled (909053707216233199/1000000000000000000:ℚ) (8694384871685,8696186882324), powerIntervalFromScaled (102032173551619619/100000000000000000:ℚ) (10299139097159,10299589439821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1376132420464733199/1000000000000000000:ℚ) (15964427730589,15975509762843), powerIntervalFromScaled (149669657369629619/100000000000000000:ℚ) (18054743767779,18070575010336)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36478271783782,36699536814157), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (696223589188987231/500000000000000000:ℚ) (16242488095178,16254179505716), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (464318057300787231/500000000000000000:ℚ) (8970571961921,8972015603422), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (700040232523937231/500000000000000000:ℚ) (16373108272613,16385088392081), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334)⟩,⟨powerIntervalFromScaled (51782683830313547/200000000000000000:ℚ) (1376980274015,1381030253300), powerIntervalFromScaled (553229591280056177/1000000000000000000:ℚ) (4195345565596,4200746931100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083)⟩,⟨powerIntervalFromScaled (72772716575333547/200000000000000000:ℚ) (2268661542750,2273651946174), powerIntervalFromScaled (632731678407456177/1000000000000000000:ℚ) (5108948571885,5114033497809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334), powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667)⟩,⟨powerIntervalFromScaled (400141055407488077/1000000000000000000:ℚ) (2608142947157,2613340245688), powerIntervalFromScaled (542524170590696429/1000000000000000000:ℚ) (4076766743025,4082188809218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571)⟩,⟨powerIntervalFromScaled (517906916217088077/1000000000000000000:ℚ) (3808241423675,3813691243355), powerIntervalFromScaled (647186284778896429/1000000000000000000:ℚ) (5281110347535,5286107108019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (422009852132076459/1000000000000000000:ℚ) (2819938832702,2825231418249), powerIntervalFromScaled (280102861492409753/500000000000000000:ℚ) (4273197191505,4278582258028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (552766000344276459/1000000000000000000:ℚ) (4190188197879,4195590567999), powerIntervalFromScaled (338883256187159753/500000000000000000:ℚ) (5651263762199,5656043162564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (365558601236459753/500000000000000000:ℚ) (6315816843141,6320117365510)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556)⟩,⟨powerIntervalFromScaled (231234810389686957/500000000000000000:ℚ) (3225373671431,3230784258927), powerIntervalFromScaled (265877518155388939/500000000000000000:ℚ) (3958580380186,3964017995184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180)⟩,⟨powerIntervalFromScaled (299891058658486957/500000000000000000:ℚ) (4723372142993,4728622907798), powerIntervalFromScaled (331201427624688939/500000000000000000:ℚ) (5464298765925,5469192594498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146)⟩,⟨powerIntervalFromScaled (478480983645986107/1000000000000000000:ℚ) (3390538961489,3395975390580), powerIntervalFromScaled (514407902821237431/1000000000000000000:ℚ) (3770549584290,3776001098901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2840903574586,2857581042451)⟩,⟨powerIntervalFromScaled (619086292415486107/1000000000000000000:ℚ) (4948102178142,4953261718039), powerIntervalFromScaled (651665318441737431/1000000000000000000:ℚ) (5334825519175,5339793058069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2302188907502,2317969639357)⟩,⟨powerIntervalFromScaled (673047432724886107/1000000000000000000:ℚ) (5593622870435,5598438539439), powerIntervalFromScaled (705764382204037431/1000000000000000000:ℚ) (5997082012134,6001625845568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602)⟩,⟨powerIntervalFromScaled (476713990664968973/1000000000000000000:ℚ) (3372182894883,3377617051643), powerIntervalFromScaled (512347143763136511/1000000000000000000:ℚ) (3748406753736,3753859004188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2840903574586,2857581042451), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (620621637550768973/1000000000000000000:ℚ) (4966118280004,4971269842953), powerIntervalFromScaled (652925170482636511/1000000000000000000:ℚ) (5349965561518,5354924719081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2302188907502,2317969639357), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (674238348047868973/1000000000000000000:ℚ) (5608151468888,5612958078776), powerIntervalFromScaled (706796637191036511/1000000000000000000:ℚ) (6009956544491,6014491027179)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072)⟩,⟨powerIntervalFromScaled (236988094007675717/500000000000000000:ℚ) (3343804521642,3349234873779), powerIntervalFromScaled (509312923835827877/1000000000000000000:ℚ) (3715879803616,3721332783315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3125419580895,3142371970549)⟩,⟨powerIntervalFromScaled (310597766283825717/500000000000000000:ℚ) (4972857851427,4978006405421), powerIntervalFromScaled (653221854882227877/1000000000000000000:ℚ) (5353532899534,5358490073025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617)⟩,⟨powerIntervalFromScaled (337182311980425717/500000000000000000:ℚ) (5609692678397,5614498324013), powerIntervalFromScaled (706762908180427877/1000000000000000000:ℚ) (6009535729220,6014070518191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709)⟩,⟨powerIntervalFromScaled (235134786894359127/500000000000000000:ℚ) (3305505977930,3310930629208), powerIntervalFromScaled (505307472389714249/1000000000000000000:ℚ) (3673079736967,3678533033048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3125419580895,3142371970549), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (310404907698659127/500000000000000000:ℚ) (4968327837359,4973478415318), powerIntervalFromScaled (652557423334614249/1000000000000000000:ℚ) (5345544815112,5350506426507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (336713712974959127/500000000000000000:ℚ) (5598257302475,5603070087801), powerIntervalFromScaled (705664499283614249/1000000000000000000:ℚ) (5995836714977,6000381450700)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758)⟩,⟨powerIntervalFromScaled (58199531593224689/125000000000000000:ℚ) (3257419692935,3262836254596), powerIntervalFromScaled (500333139750760039/1000000000000000000:ℚ) (3620147099713,3625599764330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546)⟩,⟨powerIntervalFromScaled (77433304558374689/125000000000000000:ℚ) (4952560935517,4957718510251), powerIntervalFromScaled (650934055068860039/1000000000000000000:ℚ) (5326043964596,5331016335708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396)⟩,⟨powerIntervalFromScaled (22997922113928109/50000000000000000:ℚ) (3199708839505,3205114302491), powerIntervalFromScaled (123598101066036227/250000000000000000:ℚ) (3557252408769,3562702831217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (30858373217113109/50000000000000000:ℚ) (4925615535469,4930784895419), powerIntervalFromScaled (162088515881261227/250000000000000000:ℚ) (5295098339503,5300087567939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319)⟩,⟨powerIntervalFromScaled (28334904944924341/62500000000000000:ℚ) (3132567955265,3137958563284), powerIntervalFromScaled (243743940121852453/500000000000000000:ℚ) (3484596733485,3490042513196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126)⟩,⟨powerIntervalFromScaled (38369693258630591/62500000000000000:ℚ) (4887575751888,4892761377629), powerIntervalFromScaled (322409951982402453/500000000000000000:ℚ) (5252801314941,5257813150870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112)⟩,⟨powerIntervalFromScaled (222899413451912809/500000000000000000:ℚ) (3056223749469,3061594872986), powerIntervalFromScaled (5995279087170867/12500000000000000:ℚ) (3402412443787,3407850264253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (304855822404212809/500000000000000000:ℚ) (4838551552857,4843757494315), powerIntervalFromScaled (8004177276977117/12500000000000000:ℚ) (5199271786857,5204311510584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856)⟩,⟨powerIntervalFromScaled (416937619792411193/1000000000000000000:ℚ) (2770347226531,2775619682396), powerIntervalFromScaled (481028422901500251/1000000000000000000:ℚ) (3417058328591,3422497780780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (587588157671411193/1000000000000000000:ℚ) (4583141199143,4588440911749), powerIntervalFromScaled (645129428284000251/1000000000000000000:ℚ) (5256501401568,5261511279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323)⟩,⟨powerIntervalFromScaled (99072378505850363/250000000000000000:ℚ) (2571390248010,2576568471979), powerIntervalFromScaled (229690097581762091/500000000000000000:ℚ) (3193808274454,3199212516239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508)⟩,⟨powerIntervalFromScaled (154525740201225363/250000000000000000:ℚ) (4936574493189,4941739086241), powerIntervalFromScaled (338699035886012091/500000000000000000:ℚ) (5646756698878,5651538966646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323), powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203)⟩,⟨powerIntervalFromScaled (371844760879211359/1000000000000000000:ℚ) (2342049612335,2347090761518), powerIntervalFromScaled (433957280965850551/1000000000000000000:ℚ) (2937850420179,2943185718610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (597324200000511359/1000000000000000000:ℚ) (4694997822895,4700258995295), powerIntervalFromScaled (656133294254150551/1000000000000000000:ℚ) (5388580239553,5393517733753)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223876638028412769/500000000000000000:ℚ) (3075904006472,3081280420286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (316188584618912769/500000000000000000:ℚ) (5104749063638,5109836034007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (336841095914462769/500000000000000000:ℚ) (5601365134775,5606175983135)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (695369780470550551/1000000000000000000:ℚ) (5867929462768,5872564820914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012)⟩,⟨powerIntervalFromScaled (1409462147680591/62500000000000000:ℚ) (38337894621,38655165682), powerIntervalFromScaled (367129070348450551/1000000000000000000:ℚ) (2298598197197,2303609719579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595)⟩,⟨powerIntervalFromScaled (277423187157775717/500000000000000000:ℚ) (4213347792992,4218745578288), powerIntervalFromScaled (192856363440136227/250000000000000000:ℚ) (6833254451881,6837109774332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16887153341748,16928551334949)⟩,⟨powerIntervalFromScaled (114474875775175717/500000000000000000:ℚ) (1149617439121,1153306951897), powerIntervalFromScaled (107069947123986227/250000000000000000:ℚ) (2881626327950,2886942151856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343)⟩,⟨powerIntervalFromScaled (173640463508075717/500000000000000000:ℚ) (2118584807807,2123460351257), powerIntervalFromScaled (143560392908836227/250000000000000000:ℚ) (4431206881871,4436552448991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (322869480577486957/500000000000000000:ℚ) (5263790247703,5268796258437), powerIntervalFromScaled (879971512491836511/1000000000000000000:ℚ) (8289328801511,8291632797364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16887153341748,16928551334949), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (152587632554886957/500000000000000000:ℚ) (1752606958621,1757133800933), powerIntervalFromScaled (521835890991536511/1000000000000000000:ℚ) (3850706894759,3856154143150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (225037308900986957/500000000000000000:ℚ) (3099330874311,3104713342428), powerIntervalFromScaled (696648344051436511/1000000000000000000:ℚ) (5883767222394,5888391581531)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566)⟩,⟨powerIntervalFromScaled (771314013420659007/1000000000000000000:ℚ) (6831806089381,6835662741053), powerIntervalFromScaled (450116405355659753/500000000000000000:ℚ) (8570878180544,8572836272755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19105553798367,19163439538567)⟩,⟨powerIntervalFromScaled (416005190147059007/1000000000000000000:ℚ) (2761261325661,2766529951577), powerIntervalFromScaled (267285585155709753/500000000000000000:ℚ) (3989379165735,3994813226061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (14535494113/10278988800:ℚ) (20990652085281,21063509088491)⟩,⟨powerIntervalFromScaled (589474523471359007/1000000000000000000:ℚ) (4604746356861,4610038937383), powerIntervalFromScaled (362289062651909753/500000000000000000:ℚ) (6233105530324,6237471528908)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952)⟩,⟨powerIntervalFromScaled (816381242249276459/1000000000000000000:ℚ) (7425428666933,7428703514313), powerIntervalFromScaled (475101556088229293/500000000000000000:ℚ) (9277913153652,9278943228880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19105553798367,19163439538567), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (453671360458776459/1000000000000000000:ℚ) (3135740620946,3141131978558), powerIntervalFromScaled (288497590906979293/500000000000000000:ℚ) (4462419601984,4467756370034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (20990652085281,21063509088491), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (642181189150176459/1000000000000000000:ℚ) (5221291552214,5226319902399), powerIntervalFromScaled (391356067373579293/500000000000000000:ℚ) (6980449774695,6984167657395)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320)⟩,⟨powerIntervalFromScaled (13447110665713609/15625000000000000:ℚ) (8023167275126,8025785265862), powerIntervalFromScaled (999375239360796429/1000000000000000000:ℚ) (9990834289649,9990847860256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616)⟩,⟨powerIntervalFromScaled (3831918268270867/7812500000000000:ℚ) (3516082154886,3521530219351), powerIntervalFromScaled (618601052090396429/1000000000000000000:ℚ) (4942412591967,4947574630867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652)⟩,⟨powerIntervalFromScaled (21704438274599093/31250000000000000:ℚ) (5857683181195,5862325621481), powerIntervalFromScaled (840545484993996429/1000000000000000000:ℚ) (7750138312085,7753064818973)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843)⟩,⟨powerIntervalFromScaled (185150543451768569/200000000000000000:ℚ) (8929732540490,8931229975559), powerIntervalFromScaled (200633911316912601/200000000000000000:ℚ) (10046471899681,10046540999039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21066000919831,21139473409092)⟩,⟨powerIntervalFromScaled (109637037784628569/200000000000000000:ℚ) (4139336256069,4144748026582), powerIntervalFromScaled (123720969121892601/200000000000000000:ℚ) (4942457064013,4947619083417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652), powerIntervalFromScaled (30554201911/20557977600:ℚ) (23349295918571,23442001792418)⟩,⟨powerIntervalFromScaled (153659263214828569/200000000000000000:ℚ) (6792623023717,6796515462536), powerIntervalFromScaled (169771536788412601/200000000000000000:ℚ) (7862853016778,7865653855565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738)⟩,⟨powerIntervalFromScaled (947751822189088077/1000000000000000000:ℚ) (9242815146989,9243893222270), powerIntervalFromScaled (513307765419167309/500000000000000000:ℚ) (10392350784587,10392944109652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21066000919831,21139473409092), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (566458516957288077/1000000000000000000:ℚ) (4343362793985,4348731369845), powerIntervalFromScaled (319127707034317309/500000000000000000:ℚ) (5174524475462,5179576816739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (23349295918571,23442001792418), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (794788016831288077/1000000000000000000:ℚ) (7139039311320,7142603977215), powerIntervalFromScaled (438473377559217309/500000000000000000:ℚ) (8247554612228,8249908736786)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222)⟩,⟨powerIntervalFromScaled (193907158445232449/200000000000000000:ℚ) (9556200872643,9556843469040), powerIntervalFromScaled (1049851171998956177/1000000000000000000:ℚ) (10738771263926,10739906781863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21878792323508,21958983888145)⟩,⟨powerIntervalFromScaled (116902446296552449/200000000000000000:ℚ) (4547981108593,4553292105158), powerIntervalFromScaled (657690802691256177/1000000000000000000:ℚ) (5407359101134,5412285911902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24330286803980,24431585671767)⟩,⟨powerIntervalFromScaled (164237553169932449/200000000000000000:ℚ) (7489663685237,7492871261480), powerIntervalFromScaled (904950981053456177/1000000000000000000:ℚ) (8636870131935,8638745151993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456)⟩,⟨powerIntervalFromScaled (495551462980135397/500000000000000000:ℚ) (9869725950389,9869917659814), powerIntervalFromScaled (1072874591390481591/1000000000000000000:ℚ) (11085563622000,11087258548482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21878792323508,21958983888145), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (301172331947935397/500000000000000000:ℚ) (4753012216697,4758251840128), powerIntervalFromScaled (676909157595681591/1000000000000000000:ℚ) (5640777673840,5645563737256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24330286803980,24431585671767), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354)⟩,⟨powerIntervalFromScaled (423747055971535397/500000000000000000:ℚ) (7844327251959,7847148910625), powerIntervalFromScaled (932868742880281591/1000000000000000000:ℚ) (9030628797128,9031992832666)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620)⟩,⟨powerIntervalFromScaled (512176726948362589/500000000000000000:ℚ) (10358818530693,10359360275203), powerIntervalFromScaled (268179147154588739/250000000000000000:ℚ) (11083171789601,11084862802039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22499153582169,22584569501679)⟩,⟨powerIntervalFromScaled (315928038495812589/500000000000000000:ℚ) (5098578212535,5103668177777), powerIntervalFromScaled (168711707206063739/250000000000000000:ℚ) (5615579275224,5620381232068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354), powerIntervalFromScaled (21061634327/13705318400:ℚ) (25080159206433,25188152753441)⟩,⟨powerIntervalFromScaled (442803766599712589/500000000000000000:ℚ) (8367345556691,8369555100235), powerIntervalFromScaled (233801288500113739/250000000000000000:ℚ) (9063834795274,9065154562013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095)⟩,⟨powerIntervalFromScaled (16173502349738779/15625000000000000:ℚ) (10518489445565,10519278237258), powerIntervalFromScaled (1083934636167629069/1000000000000000000:ℚ) (11253396029811,11255367505983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22499153582169,22584569501679), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330)⟩,⟨powerIntervalFromScaled (20022986591899433/31250000000000000:ℚ) (5204054568294,5209091833359), powerIntervalFromScaled (684159360191129069/1000000000000000000:ℚ) (5729648256176,5734376940883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21061634327/13705318400:ℚ) (25080159206433,25188152753441), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183)⟩,⟨powerIntervalFromScaled (28088629167724433/31250000000000000:ℚ) (8551374123966,8553356624667), powerIntervalFromScaled (948949154776429069/1000000000000000000:ℚ) (9259953475412,9261008136890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128)⟩,⟨powerIntervalFromScaled (1045799875854446897/1000000000000000000:ℚ) (10678111216013,10679150578558), powerIntervalFromScaled (1095098434131696409/1000000000000000000:ℚ) (11423612526553,11425868279673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22917864640924,23006852427702)⟩,⟨powerIntervalFromScaled (649559002376146897/1000000000000000000:ℚ) (5309543792028,5314525184672), powerIntervalFromScaled (693416455989096409/1000000000000000000:ℚ) (5843759606496,5848411628104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183), powerIntervalFromScaled (12755637691/8223191040:ℚ) (25586815755289,25699392650346)⟩,⟨powerIntervalFromScaled (912040774434546897/1000000000000000000:ℚ) (8736335965651,8738084368207), powerIntervalFromScaled (962670478253496409/1000000000000000000:ℚ) (9457077132046,9457859138007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128), powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808)⟩,⟨powerIntervalFromScaled (132055053909671327/125000000000000000:ℚ) (10837664885679,10838958255331), powerIntervalFromScaled (553103882393577731/500000000000000000:ℚ) (11593801663465,11596345415889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22917864640924,23006852427702), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (82290772020171327/125000000000000000:ℚ) (5415025764505,5419948185879), powerIntervalFromScaled (351308951331177731/500000000000000000:ℚ) (5957892662095,5962464706508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/8223191040:ℚ) (25586815755289,25699392650346), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (115652660949733827/125000000000000000:ℚ) (8922212037962,8923719348928), powerIntervalFromScaled (488184469746627731/500000000000000000:ℚ) (9655186411186,9655688274679)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088)⟩,⟨powerIntervalFromScaled (133378202493704961/125000000000000000:ℚ) (10997131730561,10998682456573), powerIntervalFromScaled (223452482592172027/200000000000000000:ℚ) (11763944055242,11766779438857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23340691002329,23433322349216)⟩,⟨powerIntervalFromScaled (83379612432617461/125000000000000000:ℚ) (5520480701912,5525341126244), powerIntervalFromScaled (142352697834732027/200000000000000000:ℚ) (6072027086976,6076515916657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (64371473929/41115955200:ℚ) (26098873843703,26216131016902)⟩,⟨powerIntervalFromScaled (117297188278629961/125000000000000000:ℚ) (9108983596721,9110242884477), powerIntervalFromScaled (198008871188452027/200000000000000000:ℚ) (9854262251393,9854476548759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796)⟩,⟨powerIntervalFromScaled (1077555247448188487/1000000000000000000:ℚ) (11156493253982,11158304599022), powerIntervalFromScaled (1128262165973394797/1000000000000000000:ℚ) (11934020542719,11937151099330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23340691002329,23433322349216), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541)⟩,⟨powerIntervalFromScaled (675690981688788487/1000000000000000000:ℚ) (5625889145609,5630684619881), powerIntervalFromScaled (720853006947894797/1000000000000000000:ℚ) (6186142863485,6190545317144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64371473929/41115955200:ℚ) (26098873843703,26216131016902), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833)⟩,⟨powerIntervalFromScaled (951509265826188487/1000000000000000000:ℚ) (9296632187221,9297636581933), powerIntervalFromScaled (1003696547377094797/1000000000000000000:ℚ) (10054205244943,10054285874094)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655)⟩,⟨powerIntervalFromScaled (1088029121578812577/1000000000000000000:ℚ) (11315731181744,11317806322309), powerIntervalFromScaled (1139206813583336551/1000000000000000000:ℚ) (12104012188123,12107441369847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23767637591226,23863984634992)⟩,⟨powerIntervalFromScaled (684288234458612577/1000000000000000000:ℚ) (5731231952416,5735959596020), powerIntervalFromScaled (729886249817036551/1000000000000000000:ℚ) (6300220283075,6304533275339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26616340478347,26738375495326)⟩,⟨powerIntervalFromScaled (964616403964012577/1000000000000000000:ℚ) (9485139634577,9485882328144), powerIntervalFromScaled (1017325335850436551/1000000000000000000:ℚ) (10254855921549,10255238774354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296)⟩,⟨powerIntervalFromScaled (1098447052328614197/1000000000000000000:ℚ) (11474827457478,11477169484322), powerIntervalFromScaled (287524036983662913/250000000000000000:ℚ) (12273900270530,12277631440198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23767637591226,23863984634992), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (692828471536314197/1000000000000000000:ℚ) (5836490285414,5841147289804), powerIntervalFromScaled (184715753491912913/250000000000000000:ℚ) (6414239937526,6418460458605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26616340478347,26738375495326), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (977698760248414197/1000000000000000000:ℚ) (9674488034596,9674962280595), powerIntervalFromScaled (257732636409912913/250000000000000000:ℚ) (10456410401739,10457102712133)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271)⟩,⟨powerIntervalFromScaled (34650276619310069/31250000000000000:ℚ) (11633764238159,11636376156715), powerIntervalFromScaled (1160929963504543001/1000000000000000000:ℚ) (12443666281482,12447702713038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24198709296561,24298844615120)⟩,⟨powerIntervalFromScaled (21915984649766319/31250000000000000:ℚ) (5941645605187,5946229233520), powerIntervalFromScaled (747783097889443001/1000000000000000000:ℚ) (6528182710610,6532307825949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (3856355581/2418585600:ℚ) (27139222610574,27266133668196)⟩,⟨powerIntervalFromScaled (30961130508428819/31250000000000000:ℚ) (9864659745051,9864858858671), powerIntervalFromScaled (1044512003197043001/1000000000000000000:ℚ) (10658850765181,10659859703941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074)⟩,⟨powerIntervalFromScaled (559557167127672017/500000000000000000:ℚ) (11792523889801,11795408620610), powerIntervalFromScaled (1171708057054127481/1000000000000000000:ℚ) (12613291920776,12617636799684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24198709296561,24298844615120), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791)⟩,⟨powerIntervalFromScaled (354868582078922017/500000000000000000:ℚ) (6046679661528,6051187248292), powerIntervalFromScaled (756646302325827481/1000000000000000000:ℚ) (6642029770159,6646056620082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (27139222610574,27266133668196), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543)⟩,⟨powerIntervalFromScaled (501894247779572017/500000000000000000:ℚ) (10055554735374,10055637377412), powerIntervalFromScaled (1058069537101027481/1000000000000000000:ℚ) (10862159340101,10863492014890)⟩⟩])

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004)⟩,⟨powerIntervalFromScaled (45442144000558877/40000000000000000:ℚ) (12054958408418,12058301050748), powerIntervalFromScaled (1170456056364666521/1000000000000000000:ℚ) (12593550530290,12597859336247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24524723104287,24627747522026)⟩,⟨powerIntervalFromScaled (28991821667982877/40000000000000000:ℚ) (6235849996434,6240213848373), powerIntervalFromScaled (754436424266866521/1000000000000000000:ℚ) (6613585455399,6617637129205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543), powerIntervalFromScaled (26401203593/16446382080:ℚ) (27534942281010,27665575188127)⟩,⟨powerIntervalFromScaled (40939433906674877/40000000000000000:ℚ) (10345966564354,10346488582216), powerIntervalFromScaled (1058219190876966521/1000000000000000000:ℚ) (10864410342802,10865746633793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148)⟩,⟨powerIntervalFromScaled (285299277153183131/250000000000000000:ℚ) (12135007263277,12138491278088), powerIntervalFromScaled (146971189919836839/125000000000000000:ℚ) (12677400076604,12681862415060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24524723104287,24627747522026), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24633910971944,24737907581613)⟩,⟨powerIntervalFromScaled (182249552351833131/250000000000000000:ℚ) (6288976158366,6293298105187), powerIntervalFromScaled (94848965250649339/125000000000000000:ℚ) (6669681576832,6673684121688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26401203593/16446382080:ℚ) (27534942281010,27665575188127), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27667527137354,27799413059454)⟩,⟨powerIntervalFromScaled (257505031769908131/250000000000000000:ℚ) (10442884158469,10443555519344), powerIntervalFromScaled (133117783723661839/125000000000000000:ℚ) (10965687452179,10967187158147)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148), powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495)⟩,⟨powerIntervalFromScaled (1146326453611621449/1000000000000000000:ℚ) (12215002981521,12218629058915), powerIntervalFromScaled (590534459761488789/500000000000000000:ℚ) (12761203435015,12765820044946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24633910971944,24737907581613), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24743357264071,24848330656435)⟩,⟨powerIntervalFromScaled (733186449601921449/1000000000000000000:ℚ) (6342062515885,6346341925486), powerIntervalFromScaled (381566334758488789/500000000000000000:ℚ) (6725742784685,6729695533564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27667527137354,27799413059454), powerIntervalFromScaled (44199767813/27410636800:ℚ) (27800451321331,27933596473851)⟩,⟨powerIntervalFromScaled (1036548066142921449/1000000000000000000:ℚ) (10539993685942,10540816025957), powerIntervalFromScaled (535829625629288789/500000000000000000:ℚ) (11067170125112,11068834971830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907)⟩,⟨powerIntervalFromScaled (230288322493133547/200000000000000000:ℚ) (12294943427920,12298712247495), powerIntervalFromScaled (296588558088197287/250000000000000000:ℚ) (12844958399691,12849730009222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24743357264071,24848330656435), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (147472048038413547/200000000000000000:ℚ) (6395106885523,6399343134635), powerIntervalFromScaled (191864810696322287/250000000000000000:ℚ) (6781766831335,6785669126366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44199767813/27410636800:ℚ) (27800451321331,27933596473851), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (208613929183613547/200000000000000000:ℚ) (10637293068055,10638268015636), powerIntervalFromScaled (269592528676022287/250000000000000000:ℚ) (11168856242951,11170687948365)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119)⟩,⟨powerIntervalFromScaled (1156542562750842299/1000000000000000000:ℚ) (12374826479364,12378738710240), powerIntervalFromScaled (23832508669480657/20000000000000000:ℚ) (12928662776913,12933590103347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (105078058507/68526592000:ℚ) (24963025421438,25069966178600)⟩,⟨powerIntervalFromScaled (741519559206442299/1000000000000000000:ℚ) (6448107100081,6452299574248), powerIntervalFromScaled (15435428358442657/20000000000000000:ℚ) (6837751485317,6841602677762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (133192588913/82231910400:ℚ) (28067318097639,28203000396044)⟩,⟨powerIntervalFromScaled (1049584847579342299/1000000000000000000:ℚ) (10734780240153,10735909416034), powerIntervalFromScaled (21701496793330657/20000000000000000:ℚ) (11270743700963,11272743975196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744)⟩,⟨powerIntervalFromScaled (4646517128653321/4000000000000000:ℚ) (12454650024759,12458706325606), powerIntervalFromScaled (1196882498643064897/1000000000000000000:ℚ) (13012314384987,13017398134832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (24963025421438,25069966178600), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25073247436193,25181178788990)⟩,⟨powerIntervalFromScaled (2982657539166921/4000000000000000:ℚ) (6501061008420,6505209101972), powerIntervalFromScaled (776069171167664897/1000000000000000000:ℚ) (6893694531128,6897493981359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133192588913/82231910400:ℚ) (28067318097639,28203000396044), powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387)⟩,⟨powerIntervalFromScaled (4224374609647321/4000000000000000:ℚ) (10832453151422,10833738168647), powerIntervalFromScaled (1091773405807364897/1000000000000000000:ℚ) (11372830408140,11375000953500)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267)⟩,⟨powerIntervalFromScaled (116670174851819043/100000000000000000:ℚ) (12534411964911,12538612983978), powerIntervalFromScaled (240425080748812889/200000000000000000:ℚ) (13095911054113,13101151923107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25073247436193,25181178788990), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25183728174453,25292654740714)⟩,⟨powerIntervalFromScaled (74979469521199043/100000000000000000:ℚ) (6553966475263,6558069591288), powerIntervalFromScaled (156070495777752889/200000000000000000:ℚ) (6949593769036,6953340846508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387), powerIntervalFromScaled (133785874387/82231910400:ℚ) (28335543458786,28473787880894)⟩,⟨powerIntervalFromScaled (106259604181079043/100000000000000000:ℚ) (10930309764691,10931752228627), powerIntervalFromScaled (219693158581352889/200000000000000000:ℚ) (11475114286993,11477456797971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052)⟩,⟨powerIntervalFromScaled (234351987949602991/200000000000000000:ℚ) (12614110212417,12618456587561), powerIntervalFromScaled (1207354124789056979/1000000000000000000:ℚ) (13179450626297,13184849299434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25183728174453,25292654740714), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (150782093769462991/200000000000000000:ℚ) (6606821380998,6610878931320), powerIntervalFromScaled (784621317577656979/1000000000000000000:ℚ) (7005447014877,7009141098107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133785874387/82231910400:ℚ) (28335543458786,28473787880894), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791)⟩,⟨powerIntervalFromScaled (213818399456122991/200000000000000000:ℚ) (11028348056242,11029949564579), powerIntervalFromScaled (1105151980862956979/1000000000000000000:ℚ) (11577593273359,11580109436641)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334)⟩,⟨powerIntervalFromScaled (1176803833901775987/1000000000000000000:ℚ) (12693742691559,12698235050267), powerIntervalFromScaled (606284318957485851/500000000000000000:ℚ) (13262930955217,13268488106776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25405466119064,25516396992690)⟩,⟨powerIntervalFromScaled (758011684192275987/1000000000000000000:ℚ) (6659623621483,6663635026635), powerIntervalFromScaled (394437831925285851/500000000000000000:ℚ) (7061252099877,7064892576414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791), powerIntervalFromScaled (44793053287/27410636800:ℚ) (28605128250383,28745959851087)⟩,⟨powerIntervalFromScaled (1075581500433275987/1000000000000000000:ℚ) (11126566015609,11128328158370), powerIntervalFromScaled (555915974845135851/500000000000000000:ℚ) (11680265316208,11682956810675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231)⟩,⟨powerIntervalFromScaled (47273336365755411/40000000000000000:ℚ) (12773307338200,12777946297623), powerIntervalFromScaled (1217768919384390459/1000000000000000000:ℚ) (13346349906156,13352066199725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25405466119064,25516396992690), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855)⟩,⟨powerIntervalFromScaled (30483932794211411/40000000000000000:ℚ) (6712371107863,6716335797061), powerIntervalFromScaled (793115494446790459/1000000000000000000:ℚ) (7117006870462,7120593136868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44793053287/27410636800:ℚ) (28605128250383,28745959851087), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577)⟩,⟨powerIntervalFromScaled (43282581319487411/40000000000000000:ℚ) (11224961645385,11226886004932), powerIntervalFromScaled (1118505679518990459/1000000000000000000:ℚ) (11783128377469,11785996874207)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733)⟩,⟨powerIntervalFromScaled (1186848643752492003/1000000000000000000:ℚ) (12852802099672,12857588266650), powerIntervalFromScaled (1222954945582643433/1000000000000000000:ℚ) (13429705355870,13435581444373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25628239849120,25741193582178)⟩,⟨powerIntervalFromScaled (766170354557192003/1000000000000000000:ℚ) (6765061766386,6768979177502), powerIntervalFromScaled (797340786227143433/1000000000000000000:ℚ) (7172709188085,7176240649904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577), powerIntervalFromScaled (26994489067/16446382080:ℚ) (28876073314818,29019517225839)⟩,⟨powerIntervalFromScaled (1088541076766492003/1000000000000000000:ℚ) (11323532961048,11325621112088), powerIntervalFromScaled (1125173150593243433/1000000000000000000:ℚ) (11886180431839,11889227594140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709)⟩,⟨powerIntervalFromScaled (1191849516119216793/1000000000000000000:ℚ) (12932224934690,12937158905781), powerIntervalFromScaled (1228126693017155917/1000000000000000000:ℚ) (13512995192494,13519031718222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25628239849120,25741193582178), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (770227767130016793/1000000000000000000:ℚ) (6817693538220,6821563117758), powerIntervalFromScaled (801551516172655917/1000000000000000000:ℚ) (7228356929044,7231833000779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26994489067/16446382080:ℚ) (28876073314818,29019517225839), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1095011113699816793/1000000000000000000:ℚ) (11422277990775,11424531500367), powerIntervalFromScaled (1131834343269955917/1000000000000000000:ℚ) (11989419466604,11992646949974)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907)⟩,⟨powerIntervalFromScaled (239367200949384803/200000000000000000:ℚ) (13011573813235,13016656174742), powerIntervalFromScaled (1233284138316658931/1000000000000000000:ℚ) (13596217315457,13602414910089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25852049956385,25967045154579)⟩,⟨powerIntervalFromScaled (154854107303244803/200000000000000000:ℚ) (6870264379286,6874085582352), powerIntervalFromScaled (805747661383858931/1000000000000000000:ℚ) (7283947984315,7287368089405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (135565730809/82231910400:ℚ) (29148379491289,29294460920921)⟩,⟨powerIntervalFromScaled (220294925163764803/200000000000000000:ℚ) (11521194775260,11523615202824), powerIntervalFromScaled (1138489238018058931/1000000000000000000:ℚ) (12092843481472,12096252933638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951)⟩,⟨powerIntervalFromScaled (240361617649963927/200000000000000000:ℚ) (13090846716471,13096078044471), powerIntervalFromScaled (1238427258229197687/1000000000000000000:ℚ) (13679369635368,13685728920000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25852049956385,25967045154579), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451)⟩,⟨powerIntervalFromScaled (155659728353483927/200000000000000000:ℚ) (6922772260081,6926544550360), powerIntervalFromScaled (809929199079197687/1000000000000000000:ℚ) (7339480259387,7342843830175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135565730809/82231910400:ℚ) (29148379491289,29294460920921), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831)⟩,⟨powerIntervalFromScaled (221586319051563927/200000000000000000:ℚ) (11620281367551,11622870264874), powerIntervalFromScaled (1145137815417197687/1000000000000000000:ℚ) (12196450488403,12200043549316)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345)⟩,⟨powerIntervalFromScaled (1206765745351497987/1000000000000000000:ℚ) (13170041636638,13175422497010), powerIntervalFromScaled (1243556029621629437/1000000000000000000:ℚ) (13762450073928,13768971659104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26076897030555,26193952353068)⟩,⟨powerIntervalFromScaled (782312062043197987/1000000000000000000:ℚ) (6975215165512,6978938015240), powerIntervalFromScaled (814096106593929437/1000000000000000000:ℚ) (7394951674090,7398258151805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831), powerIntervalFromScaled (2669784633/1612390400:ℚ) (29422047615826,29570791848691)⟩,⟨powerIntervalFromScaled (1114382004252097987/1000000000000000000:ℚ) (11719535832875,11722294744116), powerIntervalFromScaled (1151780056156229437/1000000000000000000:ℚ) (12300238511435,12304016813277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473)⟩,⟨powerIntervalFromScaled (605854477442000657/500000000000000000:ℚ) (13249156576959,13254687525412), powerIntervalFromScaled (312167607369539369/250000000000000000:ℚ) (13845456563841,13852141049574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26076897030555,26193952353068), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (393155388305050657/500000000000000000:ℚ) (7027591094734,7031263984669), powerIntervalFromScaled (204562090344739369/250000000000000000:ℚ) (7450360162443,7453608997166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1612390400:ℚ) (29422047615826,29570791848691), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (560412917568600657/500000000000000000:ℚ) (11818956248468,11821886710171), powerIntervalFromScaled (289603985258164369/250000000000000000:ℚ) (12404205586530,12408170753722)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596)⟩,⟨powerIntervalFromScaled (243327539157406077/200000000000000000:ℚ) (13328189551551,13333871133654), powerIntervalFromScaled (1253770434899241759/1000000000000000000:ℚ) (13928387048713,13935235024516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26302781659273,26421915818603)⟩,⟨powerIntervalFromScaled (158058952968126077/200000000000000000:ℚ) (7079898060986,7083520480383), powerIntervalFromScaled (822385940999941759/1000000000000000000:ℚ) (7505703672492,7508894323137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (136752301757/82231910400:ℚ) (29697078521321,29848510918118)⟩,⟨powerIntervalFromScaled (225452614069566077/200000000000000000:ℚ) (11918540703422,11921644244517), powerIntervalFromScaled (1165045450951441759/1000000000000000000:ℚ) (12508349761413,12512503410619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859)⟩,⟨powerIntervalFromScaled (610775973553414787/500000000000000000:ℚ) (13407138585331,13412971336537), powerIntervalFromScaled (629428011550303683/500000000000000000:ℚ) (14011239482969,14018251527882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26302781659273,26421915818603), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212)⟩,⟨powerIntervalFromScaled (397132003106164787/500000000000000000:ℚ) (7132134091442,7135705538026), powerIntervalFromScaled (413254411567953683/500000000000000000:ℚ) (7560980166161,7564112100442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136752301757/82231910400:ℚ) (29697078521321,29848510918118), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085)⟩,⟨powerIntervalFromScaled (566846846208564787/500000000000000000:ℚ) (12018287298522,12021565440339), powerIntervalFromScaled (585834283461603683/500000000000000000:ℚ) (12612669095407,12617012835540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282)⟩,⟨powerIntervalFromScaled (49058067519799813/40000000000000000:ℚ) (13486001713924,13491986159605), powerIntervalFromScaled (25278543428228847/20000000000000000:ℚ) (14094011831751,14101188514369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26529704428145,26650936189948)⟩,⟨powerIntervalFromScaled (31928739212259813/40000000000000000:ℚ) (7184297227050,7187817206987), powerIntervalFromScaled (16612339711560847/20000000000000000:ℚ) (7616187619096,7619260313505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085), powerIntervalFromScaled (137345587231/82231910400:ℚ) (29973473037547,30127619034810)⟩,⟨powerIntervalFromScaled (45604707358991813/40000000000000000:ℚ) (12118194146084,12121648402353), powerIntervalFromScaled (23565705401284847/20000000000000000:ℚ) (12717161659294,12721697091525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770)⟩,⟨powerIntervalFromScaled (615668448853825307/500000000000000000:ℚ) (13564776983578,13570913639048), powerIntervalFromScaled (634491928637304177/500000000000000000:ℚ) (14176702070854,14184043949352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26529704428145,26650936189948), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (401079083403675307/500000000000000000:ℚ) (7236385522388,7239853550259), powerIntervalFromScaled (417355203114654177/500000000000000000:ℚ) (7671324020526,7674336960304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137345587231/82231910400:ℚ) (29973473037547,30127619034810), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (573267513873775307/500000000000000000:ℚ) (12218259369818,12221891246685), powerIntervalFromScaled (592447770797354177/500000000000000000:ℚ) (12821825535156,12826554252918)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108)⟩,⟨powerIntervalFromScaled (154525944450547369/125000000000000000:ℚ) (13643462451078,13649751821622), powerIntervalFromScaled (1274026058244336307/1000000000000000000:ℚ) (14259308186616,14266815808778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (325628606513/205579776000:ℚ) (26757665920754,26881014103687)⟩,⟨powerIntervalFromScaled (100760380687659869/125000000000000000:ℚ) (7288397045516,7291812644288), powerIntervalFromScaled (838789063102236307/1000000000000000000:ℚ) (7726387373109,7729340052221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (9195924847/5482127360:ℚ) (30251231991189,30408117101043)⟩,⟨powerIntervalFromScaled (144118213319609869/125000000000000000:ℚ) (12318481104663,12322292100692), powerIntervalFromScaled (1191499362837836307/1000000000000000000:ℚ) (12926658816231,12931582405226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963)⟩,⟨powerIntervalFromScaled (1241063641146971157/1000000000000000000:ℚ) (13722056183648,13728498764555), powerIntervalFromScaled (319763437996493837/250000000000000000:ℚ) (14341828175850,14349502079097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (26757665920754,26881014103687), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294)⟩,⟨powerIntervalFromScaled (809993096275071157/1000000000000000000:ℚ) (7340329877827,7343692578826), powerIntervalFromScaled (210713233579768837/250000000000000000:ℚ) (7781375692805,7784267613910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5482127360:ℚ) (30251231991189,30408117101043), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294)⟩,⟨powerIntervalFromScaled (1159349703318571157/1000000000000000000:ℚ) (12418857496647,12422849102832), powerIntervalFromScaled (299524178804768837/250000000000000000:ℚ) (13031659606772,13036779644980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882)⟩,⟨powerIntervalFromScaled (249181026779842517/200000000000000000:ℚ) (13800556258891,13807152535477), powerIntervalFromScaled (1284066916274101291/1000000000000000000:ℚ) (14424260045745,14432100757162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294), powerIntervalFromScaled (108975970129/68526592000:ℚ) (26986666718677,27112150194238)⟩,⟨powerIntervalFromScaled (162777659823222517/200000000000000000:ℚ) (7392182113919,7395491456802), powerIntervalFromScaled (846901998109701291/1000000000000000000:ℚ) (7836287008721,7839117683148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294), powerIntervalFromScaled (138532158179/82231910400:ℚ) (30530356205867,30690006015786)⟩,⟨powerIntervalFromScaled (233149400208442517/200000000000000000:ℚ) (12519386702752,12523560402522), powerIntervalFromScaled (1204687580264501291/1000000000000000000:ℚ) (13136826021897,13142144079582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296)⟩,⟨powerIntervalFromScaled (1250732013525066057/1000000000000000000:ℚ) (13878960764682,13885711212323), powerIntervalFromScaled (1289065528992465549/1000000000000000000:ℚ) (14506601813803,14514609850167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (26986666718677,27112150194238), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (817768634110266057/1000000000000000000:ℚ) (7443951861443,7447207394169), powerIntervalFromScaled (850936232811565549/1000000000000000000:ℚ) (7891119362994,7893888310713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (30530356205867,30690006015786), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1172137582829266057/1000000000000000000:ℚ) (12620066890756,12624424159985), powerIntervalFromScaled (1211271939600765549/1000000000000000000:ℚ) (13242156187468,13247673827182)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31565279713082,31735284606520)⟩,⟨powerIntervalFromScaled (1255544259788020783/1000000000000000000:ℚ) (13957267799096,13964172883256), powerIntervalFromScaled (80878098008276023/62500000000000000:ℚ) (14588851507745,14597027375553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27216707401497,27344345093873)⟩,⟨powerIntervalFromScaled (821634081441720783/1000000000000000000:ℚ) (7495637240977,7498838519782), powerIntervalFromScaled (53434726054232273/62500000000000000:ℚ) (7945870810644,7948577560240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (139125443653/82231910400:ℚ) (30810846502160,30973286674727)⟩,⟨powerIntervalFromScaled (1178521431873320783/1000000000000000000:ℚ) (12720896239115,12725438546129), powerIntervalFromScaled (76115610934569773/62500000000000000:ℚ) (13347648239938,13353367016532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31565279713082,31735284606520), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749)⟩,⟨powerIntervalFromScaled (1260341852550477441/1000000000000000000:ℚ) (14035475470334,14042535646591), powerIntervalFromScaled (1299019011791822213/1000000000000000000:ℚ) (14671007165435,14679351360932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27216707401497,27344345093873), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098)⟩,⟨powerIntervalFromScaled (825484621391977441/1000000000000000000:ℚ) (7547236385897,7550382975262), powerIntervalFromScaled (858960128826722213/1000000000000000000:ℚ) (8000539419457,8003183508100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (30810846502160,30973286674727), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284)⟩,⟨powerIntervalFromScaled (1184898531458277441/1000000000000000000:ℚ) (12821872936813,12826601742400), powerIntervalFromScaled (1224421068145322213/1000000000000000000:ℚ) (13453300326233,13459221786862)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433)⟩,⟨powerIntervalFromScaled (314344592884657193/250000000000000000:ℚ) (13987150080294,13994114346722), powerIntervalFromScaled (65832089365560927/50000000000000000:ℚ) (14963527156941,14972476219227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (205393458526182193/250000000000000000:ℚ) (7494830792912,7498032922302), powerIntervalFromScaled (43732610644430927/50000000000000000:ℚ) (8215910114976,8218302004391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (295880616181032193/250000000000000000:ℚ) (12800062489945,12804750912411), powerIntervalFromScaled (62263585877515927/50000000000000000:ℚ) (13790277950985,13796854065780)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601)⟩,⟨powerIntervalFromScaled (633409049664506687/500000000000000000:ℚ) (14141267378588,14148538378777), powerIntervalFromScaled (663280539268192407/500000000000000000:ℚ) (15128981547301,15138276507444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783)⟩,⟨powerIntervalFromScaled (414559095308656687/500000000000000000:ℚ) (7596031276546,7599125668398), powerIntervalFromScaled (441319855777292407/500000000000000000:ℚ) (8326234400202,8328493850440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598)⟩,⟨powerIntervalFromScaled (598080378525406687/500000000000000000:ℚ) (13000819729922,13005881937980), powerIntervalFromScaled (629225570218042407/500000000000000000:ℚ) (14004637577777,14011636522463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666)⟩,⟨powerIntervalFromScaled (1276198789236512799/1000000000000000000:ℚ) (14294950866904,14302530223647), powerIntervalFromScaled (668210835572728441/500000000000000000:ℚ) (15294028175897,15303670861456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (836602500367912799/1000000000000000000:ℚ) (7696852383787,7699837458093), powerIntervalFromScaled (445283707024478441/500000000000000000:ℚ) (8436195070396,8438320365830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1208771682083212799/1000000000000000000:ℚ) (13202128059376,13207569705640), powerIntervalFromScaled (635802075990228441/500000000000000000:ℚ) (14219611207015,14227039090797)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208)⟩,⟨powerIntervalFromScaled (51420811407936097/40000000000000000:ℚ) (14448185937178,14456075196048), powerIntervalFromScaled (336555848595775489/250000000000000000:ℚ) (15458651765019,15468643922421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760)⟩,⟨powerIntervalFromScaled (33761064423252097/40000000000000000:ℚ) (7797279826470,7800154067314), powerIntervalFromScaled (224608788284575489/250000000000000000:ℚ) (8545777205948,8547766698806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319)⟩,⟨powerIntervalFromScaled (48854204431440097/40000000000000000:ℚ) (13403973501512,13409800178994), powerIntervalFromScaled (321182652698550489/250000000000000000:ℚ) (14435184466223,14443047336807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989)⟩,⟨powerIntervalFromScaled (161847804077248093/125000000000000000:ℚ) (14600958134446,14609158764255), powerIntervalFromScaled (1355966079095177907/1000000000000000000:ℚ) (15622837190278,15633180485273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (106423796240673093/125000000000000000:ℚ) (7897299507246,7900061462337), powerIntervalFromScaled (906242763165477907/1000000000000000000:ℚ) (8654966076612,8656818186526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (154238864433248093/125000000000000000:ℚ) (13606342233629,13612559475879), powerIntervalFromScaled (1297830376956977907/1000000000000000000:ℚ) (14651343135423,14659646979138)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989), powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966)⟩,⟨powerIntervalFromScaled (651992539169462401/500000000000000000:ℚ) (14753253154629,14761766547906), powerIntervalFromScaled (682824778849961971/500000000000000000:ℚ) (15786569478412,15797265496522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183)⟩,⟨powerIntervalFromScaled (429346814242662401/500000000000000000:ℚ) (7996897516045,7999545796250), powerIntervalFromScaled (456995040010811971/500000000000000000:ℚ) (8763747138083,8765460351630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863)⟩,⟨powerIntervalFromScaled (623219484873862401/500000000000000000:ℚ) (13809220583495,13815833864743), powerIntervalFromScaled (655451655994811971/500000000000000000:ℚ) (14868073143594,14876823885521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299)⟩,⟨powerIntervalFromScaled (131312807061887287/100000000000000000:ℚ) (14905056842374,14913884315827), powerIntervalFromScaled (68763683207994587/50000000000000000:ℚ) (15949833805165,15960884052144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (86593623773807287/100000000000000000:ℚ) (8096060126681,8098593405552), powerIntervalFromScaled (46083847055919587/50000000000000000:ℚ) (8872106028696,8873678898940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (125893914854847287/100000000000000000:ℚ) (14012595025833,14019609761136), powerIntervalFromScaled (66197463941384587/50000000000000000:ℚ) (15085360565274,15094564069371)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370)⟩,⟨powerIntervalFromScaled (330552814776451047/250000000000000000:ℚ) (15056355188987,15065497983976), powerIntervalFromScaled (692419116977826601/500000000000000000:ℚ) (16112615493245,16124021395535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427)⟩,⟨powerIntervalFromScaled (218279512632051047/250000000000000000:ℚ) (8194773793585,8197190806890), powerIntervalFromScaled (464651592680676601/500000000000000000:ℚ) (8980028566257,8981459712283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (317852832013826047/250000000000000000:ℚ) (14216452178967,14223873724355), powerIntervalFromScaled (668484070897726601/500000000000000000:ℚ) (15303191617279,15312853686513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787)⟩,⟨powerIntervalFromScaled (83202155925818429/62500000000000000:ℚ) (15207134330401,15216593613412), powerIntervalFromScaled (1394343104057782663/1000000000000000000:ℚ) (16274900010309,16286662915498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (55014932565218429/62500000000000000:ℚ) (8293025148666,8295324693908), powerIntervalFromScaled (936868653122882663/1000000000000000000:ℚ) (9087500744977,9088788851426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (80240961606312179/62500000000000000:ℚ) (14420778801553,14428612454175), powerIntervalFromScaled (1349959766579982663/1000000000000000000:ℚ) (15521552655533,15531679032009)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34243094367968,34440623675401)⟩,⟨powerIntervalFromScaled (1340197630096076539/1000000000000000000:ℚ) (15357380545220,15367157408337), powerIntervalFromScaled (1403788112902507253/1000000000000000000:ℚ) (16436672967057,16448794144337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552)⟩,⟨powerIntervalFromScaled (887298704792276539/1000000000000000000:ℚ) (8390800998294,8392981934234), powerIntervalFromScaled (944373186217607253/1000000000000000000:ℚ) (9194508732546,9195652549149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34243094367968,34440623675401), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316)⟩,⟨powerIntervalFromScaled (674550259314632757/500000000000000000:ℚ) (15507080252827,15517175714205), powerIntervalFromScaled (1413173100365642337/1000000000000000000:ℚ) (16597920115334,16610400755967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (447148629289932757/500000000000000000:ℚ) (8488088320382,8490149566557), powerIntervalFromScaled (951816627876842337/1000000000000000000:ℚ) (9301038867290,9302037208396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34766338180857,34969363739900)⟩,⟨powerIntervalFromScaled (1357943015383519567/1000000000000000000:ℚ) (15656220011531,15666635015873), powerIntervalFromScaled (1422497907738656797/1000000000000000000:ℚ) (16758627346330,16771468564109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761)⟩,⟨powerIntervalFromScaled (901234440486819567/1000000000000000000:ℚ) (8584874261592,8586814797833), powerIntervalFromScaled (959198822724756797/1000000000000000000:ℚ) (9407077655455,9407929399553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34766338180857,34969363739900), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797)⟩,⟨powerIntervalFromScaled (683362488302548461/500000000000000000:ℚ) (15804786516798,15815521935831), powerIntervalFromScaled (1431762377704500007/1000000000000000000:ℚ) (16918780688808,16931983520520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (454055054923898461/500000000000000000:ℚ) (8681146134646,8682965000591), powerIntervalFromScaled (966519616754400007/1000000000000000000:ℚ) (9512611768568,9513315857817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551)⟩,⟨powerIntervalFromScaled (1357680191792791253/1000000000000000000:ℚ) (15651780632163,15662186094207), powerIntervalFromScaled (18347259018444137/12500000000000000:ℚ) (17545995219410,17560635757511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (897158059229191253/1000000000000000000:ℚ) (8527959194199,8529970910738), powerIntervalFromScaled (12483092894371637/12500000000000000:ℚ) (9980160175461,9980189534314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1327883572624991253/1000000000000000000:ℚ) (15151084430828,15160425803431), powerIntervalFromScaled (18062514951709137/12500000000000000:ℚ) (17148475289944,17162200683756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670)⟩,⟨powerIntervalFromScaled (42956449693020823/31250000000000000:ℚ) (15938496905298,15949522474438), powerIntervalFromScaled (743111265111975611/500000000000000000:ℚ) (17869929383615,17885325578599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (28445838010283323/31250000000000000:ℚ) (8711414313598,8713194598834), powerIntervalFromScaled (506597248423975611/500000000000000000:ℚ) (10193906516641,10194196944262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (21126038985102599/15625000000000000:ℚ) (15557054632635,15567256931281), powerIntervalFromScaled (735452624666375611/500000000000000000:ℚ) (17600745731814,17615513369057)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366)⟩,⟨powerIntervalFromScaled (1391287439237333199/1000000000000000000:ℚ) (16222671816740,16234319563613), powerIntervalFromScaled (150442075265659619/100000000000000000:ℚ) (18191422968814,18207577761263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (923126564616733199/1000000000000000000:ℚ) (8892588323675,8894134445100), powerIntervalFromScaled (102749378705039619/100000000000000000:ℚ) (10405379022267,10405992431239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1376132420464733199/1000000000000000000:ℚ) (15964427730589,15975509762843), powerIntervalFromScaled (149669657369629619/100000000000000000:ℚ) (18054743767779,18070575010336)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (703861126217987231/500000000000000000:ℚ) (16504206119641,16516477561607), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (467868120679737231/500000000000000000:ℚ) (9071388231078,9072697902757), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (700040232523937231/500000000000000000:ℚ) (16373108272613,16385088392081), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T7Pack4Fast.wy smallRowParametersB4T7Pack4Fast.wz smallRowParametersB4T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6750542273129/8000000000000:ℚ),(3742222273129/8000000000000:ℚ),(12733/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841)⟩,⟨powerIntervalFromScaled (400443521725436957/500000000000000000:ℚ) (7219566358914,7223051222805), powerIntervalFromScaled (893490789995036511/1000000000000000000:ℚ) (8476859353780,8478934499203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (363672165299486957/500000000000000000:ℚ) (6268052256069,6272390786951), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067)⟩,⟨powerIntervalFromScaled (381458247964136957/500000000000000000:ℚ) (6722947474742,6726902722965), powerIntervalFromScaled (867175167797336511/1000000000000000000:ℚ) (8113061953664,8115575334018)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841), powerIntervalFromScaled (16410832111/51394944000:ℚ) (859116265300,868980116692)⟩,⟨powerIntervalFromScaled (424267358976675717/500000000000000000:ℚ) (7858463877864,7861269655156), powerIntervalFromScaled (895018303136614249/1000000000000000000:ℚ) (8498131882294,8500180677899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889)⟩,⟨powerIntervalFromScaled (384001266566825717/500000000000000000:ℚ) (6788812256634,6792708158131), powerIntervalFromScaled (821904098874214249/1000000000000000000:ℚ) (7499251931633,7502449396340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067), powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207)⟩,⟨powerIntervalFromScaled (402043651850925717/500000000000000000:ℚ) (7261935143604,7265377485609), powerIntervalFromScaled (857298603283414249/1000000000000000000:ℚ) (7977842194089,7980512365523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (859116265300,868980116692), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (107381683603412189/125000000000000000:ℚ) (8001815097158,8004457717011), powerIntervalFromScaled (226223257117761227/250000000000000000:ℚ) (8636058585258,8637934631451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (96431979326449689/125000000000000000:ℚ) (6833649321240,6837504281224), powerIntervalFromScaled (206191726018861227/250000000000000000:ℚ) (7537610072003,7540766903921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207), powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679)⟩,⟨powerIntervalFromScaled (100951650731712189/125000000000000000:ℚ) (7308706467679,7312101444652), powerIntervalFromScaled (215174808161411227/250000000000000000:ℚ) (8024318385630,8026935046202)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1129177070448,1140690457628)⟩,⟨powerIntervalFromScaled (54711649486743091/62500000000000000:ℚ) (8226031109880,8228410940380), powerIntervalFromScaled (449648480851252453/500000000000000000:ℚ) (8557807848317,8559782304754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809)⟩,⟨powerIntervalFromScaled (49014315560611841/62500000000000000:ℚ) (7000308655912,7004007642084), powerIntervalFromScaled (406038613299552453/500000000000000000:ℚ) (7368058985653,7371393219422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1678016709680,1692005926588)⟩,⟨powerIntervalFromScaled (51265927805743091/62500000000000000:ℚ) (7477182229107,7480402940781), powerIntervalFromScaled (424053857513152453/500000000000000000:ℚ) (7852662065199,7855474364922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1129177070448,1140690457628), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (438742551169262809/500000000000000000:ℚ) (8254984677079,8257329908460), powerIntervalFromScaled (11265525684738367/12500000000000000:ℚ) (8584980686291,8586921088909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (391375392958712809/500000000000000000:ℚ) (6980955558446,6984672960909), powerIntervalFromScaled (10130581035390867/12500000000000000:ℚ) (7346359298164,7349715822412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1678016709680,1692005926588), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924)⟩,⟨powerIntervalFromScaled (409265829961312809/500000000000000000:ℚ) (7454145350563,7457390225148), powerIntervalFromScaled (10579476135698367/12500000000000000:ℚ) (7828903671203,7831742614033)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1331277775464,1343822322039)⟩,⟨powerIntervalFromScaled (878558711674111193/1000000000000000000:ℚ) (8269808587399,8272136046220), powerIntervalFromScaled (180433013073409861/200000000000000000:ℚ) (8597884685308,8599808871662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261)⟩,⟨powerIntervalFromScaled (780230656851911193/1000000000000000000:ℚ) (6948001947065,6951750525167), powerIntervalFromScaled (161555014504309861/200000000000000000:ℚ) (7310855934500,7314248724054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968)⟩,⟨powerIntervalFromScaled (815652247281211193/1000000000000000000:ℚ) (7415701681059,7418986643670), powerIntervalFromScaled (168690858068509861/200000000000000000:ℚ) (7789523195313,7792406065028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1331277775464,1343822322039), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (878608494926183643/1000000000000000000:ℚ) (8270496177405,8272822810912), powerIntervalFromScaled (902067431352900251/1000000000000000000:ℚ) (8596519436995,8598445340392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (776670406612783643/1000000000000000000:ℚ) (6901532267429,6905324414687), powerIntervalFromScaled (804064965772000251/1000000000000000000:ℚ) (7261639134452,7265081774806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479)⟩,⟨powerIntervalFromScaled (811617378044283643/1000000000000000000:ℚ) (7361937892419,7365278423521), powerIntervalFromScaled (839397192064700251/1000000000000000000:ℚ) (7734608073735,7737551706296)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225)⟩,⟨powerIntervalFromScaled (219408986083300363/250000000000000000:ℚ) (8257066923399,8259409660726), powerIntervalFromScaled (18019016812606861/20000000000000000:ℚ) (8580910695480,8582856206845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2604063205171,2620411043213)⟩,⟨powerIntervalFromScaled (193017992358600363/250000000000000000:ℚ) (6841658984765,6845506585068), powerIntervalFromScaled (15986367008320861/20000000000000000:ℚ) (7198827024095,7202332568264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2261160310295,2276850229254)⟩,⟨powerIntervalFromScaled (201607012707575363/250000000000000000:ℚ) (7292974640231,7296385598302), powerIntervalFromScaled (16683758725272861/20000000000000000:ℚ) (7664279552886,7667300159938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (218910694384940583/250000000000000000:ℚ) (8229566440496,8231942054394), powerIntervalFromScaled (449408620654512091/500000000000000000:ℚ) (8551110400728,8553093231016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2604063205171,2620411043213), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (191609369923415583/250000000000000000:ℚ) (6768522852685,6772437136941), powerIntervalFromScaled (396768822581412091/500000000000000000:ℚ) (7122565892002,7126146717876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2261160310295,2276850229254), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355)⟩,⟨powerIntervalFromScaled (200021374933140583/250000000000000000:ℚ) (7208966957237,7212462401378), powerIntervalFromScaled (413913967325212091/500000000000000000:ℚ) (7578693073974,7581806066352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294)⟩,⟨powerIntervalFromScaled (872630948270111359/1000000000000000000:ℚ) (8188066560449,8190491529523), powerIntervalFromScaled (179133770982259383/200000000000000000:ℚ) (8507196782546,8509234325708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2915570514299,2932332456508)⟩,⟨powerIntervalFromScaled (759769284748711359/1000000000000000000:ℚ) (6682293279083,6686284682270), powerIntervalFromScaled (157345103075639383/200000000000000000:ℚ) (7033030560857,7036698229067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355), powerIntervalFromScaled (6851793563/12848736000:ℚ) (2587791650033,2604113257637)⟩,⟨powerIntervalFromScaled (792591204635811359/1000000000000000000:ℚ) (7110104771963,7113697784409), powerIntervalFromScaled (164063776641279383/200000000000000000:ℚ) (7478038779364,7481258590593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (434301329857912113/500000000000000000:ℚ) (8132665491101,8135155862534), powerIntervalFromScaled (891508193021150551/1000000000000000000:ℚ) (8449274549491,8451383745973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2915570514299,2932332456508), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (376034980122912113/500000000000000000:ℚ) (6583168795506,6587246814155), powerIntervalFromScaled (778884892017350551/1000000000000000000:ℚ) (6930424861663,6934189973983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6851793563/12848736000:ℚ) (2587791650033,2604113257637), powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168)⟩,⟨powerIntervalFromScaled (391973452127312113/500000000000000000:ℚ) (6996613561422,7000316069947), powerIntervalFromScaled (811662778443950551/1000000000000000000:ℚ) (7362542149904,7365882059685)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513)⟩,⟨powerIntervalFromScaled (425009410903548207/500000000000000000:ℚ) (7878639437744,7881422484247), powerIntervalFromScaled (35728305757312969/40000000000000000:ℚ) (8472918056994,8474998075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3418304164860,3435413567340)⟩,⟨powerIntervalFromScaled (363050716812198207/500000000000000000:ℚ) (6252342477121,6256693391475), powerIntervalFromScaled (31075542412060969/40000000000000000:ℚ) (6904376831366,6908166324884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168), powerIntervalFromScaled (3738482437/6424368000:ℚ) (3122192018854,3139141987675)⟩,⟨powerIntervalFromScaled (377864295795448207/500000000000000000:ℚ) (6630212790824,6634249975579), powerIntervalFromScaled (32349260147200969/40000000000000000:ℚ) (7323560723957,7326940565312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (417990886371616341/500000000000000000:ℚ) (7688474474695,7691468707735), powerIntervalFromScaled (878774214614897189/1000000000000000000:ℚ) (8272785174749,8275109060164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3418304164860,3435413567340), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548)⟩,⟨powerIntervalFromScaled (352312512720466341/500000000000000000:ℚ) (5982881893511,5987435993014), powerIntervalFromScaled (755017588387897189/1000000000000000000:ℚ) (6621062106918,6625107273220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3738482437/6424368000:ℚ) (3122192018854,3139141987675), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3508398086143,3525531814730)⟩,⟨powerIntervalFromScaled (365758764811366341/500000000000000000:ℚ) (6320891760748,6325188213276), powerIntervalFromScaled (784628802988497189/1000000000000000000:ℚ) (7005545078568,7009239068173)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (392865216496138609/500000000000000000:ℚ) (7019981904604,7023662088680), powerIntervalFromScaled (434156559640910807/500000000000000000:ℚ) (8128688056726,8131183102183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (319670112537738609/500000000000000000:ℚ) (5187434238603,5192480019578), powerIntervalFromScaled (368529971260360807/500000000000000000:ℚ) (6391285730996,6395525111088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3508398086143,3525531814730), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924)⟩,⟨powerIntervalFromScaled (329643012085038609/500000000000000000:ℚ) (5426614221907,5431529978046), powerIntervalFromScaled (381975741011460807/500000000000000000:ℚ) (6736334087622,6740277351006)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (346167906685712769/500000000000000000:ℚ) (5830401713628,5835062881139)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579)⟩,⟨powerIntervalFromScaled (2806672788421/10000000000000:ℚ) (1550020626659,1554306989141), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268587119622563043/500000000000000000:ℚ) (4017915272788,4023345725225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (655262306497550551/1000000000000000000:ℚ) (5378087824717,5383031245962)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147351953253859753/500000000000000000:ℚ) (1665081039107,1669508496393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (129697719696388077/1000000000000000000:ℚ) (499361139837,501582910847), powerIntervalFromScaled (318073125730909753/500000000000000000:ℚ) (5149453788637,5154518733661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824)⟩,⟨powerIntervalFromScaled (294846225492188077/1000000000000000000:ℚ) (1666261026015,1670689867754), powerIntervalFromScaled (433404699868559753/500000000000000000:ℚ) (8108041339947,8110560601793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (482619908291456177/1000000000000000000:ℚ) (3433659379225,3439100568540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (54872985677693547/200000000000000000:ℚ) (1499219844990,1503439934034), powerIntervalFromScaled (858384563409656177/1000000000000000000:ℚ) (7992674598793,7995327736190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824), powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804)⟩,⟨powerIntervalFromScaled (100629621537533547/200000000000000000:ℚ) (3650071553044,3655524714443), powerIntervalFromScaled (1162798332757156177/1000000000000000000:ℚ) (12473018410530,12477107971446)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127)⟩,⟨powerIntervalFromScaled (81706811424075307/500000000000000000:ℚ) (700915960093,703680992675), powerIntervalFromScaled (9414536791496657/20000000000000000:ℚ) (3310223069257,3315648458035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (268028346223975307/500000000000000000:ℚ) (4005656246986,4011088286264), powerIntervalFromScaled (17276196707032657/20000000000000000:ℚ) (8066906016994,8069473294098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264)⟩,⟨powerIntervalFromScaled (418869860972925307/500000000000000000:ℚ) (7712208904953,7715177156481), powerIntervalFromScaled (24173744215770657/20000000000000000:ℚ) (13200776379493,13206215462736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (27845299094860593/125000000000000000:ℚ) (1104320378194,1107930487556), powerIntervalFromScaled (550468408001336307/1000000000000000000:ℚ) (4164657730048,4170064934625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (76553414891898093/125000000000000000:ℚ) (4870206078248,4875398985675), powerIntervalFromScaled (960969917776236307/1000000000000000000:ℚ) (9432574773423,9433391003706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077)⟩,⟨powerIntervalFromScaled (119259742009923093/125000000000000000:ℚ) (9333479902792,9334433583582), powerIntervalFromScaled (1348726729941236307/1000000000000000000:ℚ) (15500785828920,15510867850783)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646)⟩,⟨powerIntervalFromScaled (21803550740962179/62500000000000000:ℚ) (2132705796702,2137592802447), powerIntervalFromScaled (263009491233961971/500000000000000000:ℚ) (3896083420404,3901527154823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (47227217025037179/62500000000000000:ℚ) (6629014108294,6633052339646), powerIntervalFromScaled (472633158565111971/500000000000000000:ℚ) (9207270529076,9208397014263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555)⟩,⟨powerIntervalFromScaled (71226275802505929/62500000000000000:ℚ) (12110451141591,12113891704709), powerIntervalFromScaled (677687041129411971/500000000000000000:ℚ) (15612845051415,15623166902994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (189717391041798461/500000000000000000:ℚ) (2412527381667,2417614053853), powerIntervalFromScaled (562090691775507253/1000000000000000000:ℚ) (4294310997202,4299691279648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (397401919282348461/500000000000000000:ℚ) (7139247837420,7142812298396), powerIntervalFromScaled (990107725172007253/1000000000000000000:ℚ) (9855187738262,9855400684772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147)⟩,⟨powerIntervalFromScaled (600424156305698461/500000000000000000:ℚ) (13075532536249,13080735030714), powerIntervalFromScaled (1423176679777107253/1000000000000000000:ℚ) (16770344740284,16783212338146)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425)⟩,⟨powerIntervalFromScaled (799818445986653/1953125000000000:ℚ) (2698206004532,2703446822259), powerIntervalFromScaled (7471009842036637/12500000000000000:ℚ) (4699110907777,4704370587212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (26046511910464573/31250000000000000:ℚ) (7654850672270,7657881526821), powerIntervalFromScaled (12931137880930387/12500000000000000:ℚ) (10509362467574,10510137040194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954)⟩,⟨powerIntervalFromScaled (19721715856315099/15625000000000000:ℚ) (14065636904316,14072757066395), powerIntervalFromScaled (18639167806447887/12500000000000000:ℚ) (17956506891198,17972106534991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (219533495672237231/500000000000000000:ℚ) (2988746639688,2994098191394), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (435841078151887231/500000000000000000:ℚ) (8175007038960,8177447475226), powerIntervalFromScaled (107840826199089619/100000000000000000:ℚ) (11169435111799,11171267771040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (661819908020137231/500000000000000000:ℚ) (15080194721533,15089387407295), powerIntervalFromScaled (155923832325179619/100000000000000000:ℚ) (19170756227017,19189273316668)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941)⟩,⟨powerIntervalFromScaled (60330334698173547/200000000000000000:ℚ) (1722995414902,1727489375675), powerIntervalFromScaled (575736811242256177/1000000000000000000:ℚ) (4448147064044,4453487895869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083)⟩,⟨powerIntervalFromScaled (72772716575333547/200000000000000000:ℚ) (2268661542750,2273651946174), powerIntervalFromScaled (632731678407456177/1000000000000000000:ℚ) (5108948571885,5114033497809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334)⟩,⟨powerIntervalFromScaled (51782683830313547/200000000000000000:ℚ) (1376980274015,1381030253300), powerIntervalFromScaled (553229591280056177/1000000000000000000:ℚ) (4195345565596,4200746931100)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750)⟩,⟨powerIntervalFromScaled (455262638299188077/1000000000000000000:ℚ) (3151892245282,3157287345340), powerIntervalFromScaled (585174913081096429/1000000000000000000:ℚ) (4555548755084,4560857356845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571)⟩,⟨powerIntervalFromScaled (517906916217088077/1000000000000000000:ℚ) (3808241423675,3813691243355), powerIntervalFromScaled (647186284778896429/1000000000000000000:ℚ) (5281110347535,5286107108019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334), powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667)⟩,⟨powerIntervalFromScaled (400141055407488077/1000000000000000000:ℚ) (2608142947157,2613340245688), powerIntervalFromScaled (542524170590696429/1000000000000000000:ℚ) (4076766743025,4082188809218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (491089108217476459/1000000000000000000:ℚ) (3522432554571,3527881029119), powerIntervalFromScaled (307631440758609753/500000000000000000:ℚ) (4903328115241,4908507058263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (552766000344276459/1000000000000000000:ℚ) (4190188197879,4195590567999), powerIntervalFromScaled (338883256187159753/500000000000000000:ℚ) (5651263762199,5656043162564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (422009852132076459/1000000000000000000:ℚ) (2819938832702,2825231418249), powerIntervalFromScaled (280102861492409753/500000000000000000:ℚ) (4273197191505,4278582258028)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105)⟩,⟨powerIntervalFromScaled (269562417512236957/500000000000000000:ℚ) (4039341061631,4044768607740), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180)⟩,⟨powerIntervalFromScaled (299891058658486957/500000000000000000:ℚ) (4723372142993,4728622907798), powerIntervalFromScaled (331201427624688939/500000000000000000:ℚ) (5464298765925,5469192594498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556)⟩,⟨powerIntervalFromScaled (231234810389686957/500000000000000000:ℚ) (3225373671431,3230784258927), powerIntervalFromScaled (265877518155388939/500000000000000000:ℚ) (3958580380186,3964017995184)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105), powerIntervalFromScaled (62579248013/102789888000:ℚ) (3440581791635,3457698226271)⟩,⟨powerIntervalFromScaled (559074574033486107/1000000000000000000:ℚ) (4260542951801,4265930811591), powerIntervalFromScaled (591064713565637431/1000000000000000000:ℚ) (4622984436411,4628270879489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2840903574586,2857581042451)⟩,⟨powerIntervalFromScaled (619086292415486107/1000000000000000000:ℚ) (4948102178142,4953261718039), powerIntervalFromScaled (651665318441737431/1000000000000000000:ℚ) (5334825519175,5339793058069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146)⟩,⟨powerIntervalFromScaled (478480983645986107/1000000000000000000:ℚ) (3390538961489,3395975390580), powerIntervalFromScaled (514407902821237431/1000000000000000000:ℚ) (3770549584290,3776001098901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (62579248013/102789888000:ℚ) (3440581791635,3457698226271), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (561346631464068973/1000000000000000000:ℚ) (4285972712084,4291354902272), powerIntervalFromScaled (592957348777736511/1000000000000000000:ℚ) (4644721195905,4650000185045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2840903574586,2857581042451), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (620621637550768973/1000000000000000000:ℚ) (4966118280004,4971269842953), powerIntervalFromScaled (652925170482636511/1000000000000000000:ℚ) (5349965561518,5354924719081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602)⟩,⟨powerIntervalFromScaled (476713990664968973/1000000000000000000:ℚ) (3372182894883,3377617051643), powerIntervalFromScaled (512347143763136511/1000000000000000000:ℚ) (3748406753736,3753859004188)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655)⟩,⟨powerIntervalFromScaled (281374426878525717/500000000000000000:ℚ) (4301690966230,4307069540187), powerIntervalFromScaled (593978414123027877/1000000000000000000:ℚ) (4656461524393,4661736424861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3125419580895,3142371970549)⟩,⟨powerIntervalFromScaled (310597766283825717/500000000000000000:ℚ) (4972857851427,4978006405421), powerIntervalFromScaled (653221854882227877/1000000000000000000:ℚ) (5353532899534,5358490073025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072)⟩,⟨powerIntervalFromScaled (236988094007675717/500000000000000000:ℚ) (3343804521642,3349234873779), powerIntervalFromScaled (509312923835827877/1000000000000000000:ℚ) (3715879803616,3721332783315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (281641766993859127/500000000000000000:ℚ) (4307689304758,4313066476263), powerIntervalFromScaled (594130464439014249/1000000000000000000:ℚ) (4658210623956,4663484911531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3125419580895,3142371970549), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (310404907698659127/500000000000000000:ℚ) (4968327837359,4973478415318), powerIntervalFromScaled (652557423334614249/1000000000000000000:ℚ) (5345544815112,5350506426507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709)⟩,⟨powerIntervalFromScaled (235134786894359127/500000000000000000:ℚ) (3305505977930,3310930629208), powerIntervalFromScaled (505307472389714249/1000000000000000000:ℚ) (3673079736967,3678533033048)⟩⟩])

private theorem secondLRLLRLChecked : secondLRLLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) false)=true :=
  by decide +kernel

private def secondLRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (51/128:ℚ) (1382847993476,1395631752922)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (132966254467/205579776000:ℚ) (3918647969395,3935760294196)⟩,⟨powerIntervalFromScaled (71256517662749689/125000000000000000:ℚ) (4383852915512,4389211209596), powerIntervalFromScaled (146729043569101239/250000000000000000:ℚ) (4575452576695,4580754791045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (61793427053/102789888000:ℚ) (3348363207739,3365446122422)⟩,⟨powerIntervalFromScaled (78385444809924689/125000000000000000:ℚ) (5042172085650,5047288912051), powerIntervalFromScaled (161108514864901239/250000000000000000:ℚ) (5248190050739,5253204320949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709), powerIntervalFromScaled (1442424607/2015488000:ℚ) (4871163956914,4887487037021)⟩,⟨powerIntervalFromScaled (59359933377437189/125000000000000000:ℚ) (3353158910434,3358590555967), powerIntervalFromScaled (123458286035376239/250000000000000000:ℚ) (3551349612445,3556799740354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1382847993476,1395631752922), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (132966254467/205579776000:ℚ) (3918647969395,3935760294196), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060)⟩,⟨powerIntervalFromScaled (284815449474369491/500000000000000000:ℚ) (4379100501150,4384460030814), powerIntervalFromScaled (586382813293460039/1000000000000000000:ℚ) (4569352955550,4574657141004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61793427053/102789888000:ℚ) (3348363207739,3365446122422), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546)⟩,⟨powerIntervalFromScaled (313072134300069491/500000000000000000:ℚ) (5031094229784,5036216222140), powerIntervalFromScaled (643411289459060039/1000000000000000000:ℚ) (5235973072336,5240993762866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1442424607/2015488000:ℚ) (4871163956914,4887487037021), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758)⟩,⟨powerIntervalFromScaled (236137042439469491/500000000000000000:ℚ) (3326200117709,3331627930532), powerIntervalFromScaled (491131214541560039/1000000000000000000:ℚ) (3522875708177,3528324210709)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (49/128:ℚ) (1268878788081,1281121371852)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060), powerIntervalFromScaled (135197042593/205579776000:ℚ) (4061361304348,4078418222951)⟩,⟨powerIntervalFromScaled (28449719771153109/50000000000000000:ℚ) (4371922646802,4377284028154), powerIntervalFromScaled (585633476139593711/1000000000000000000:ℚ) (4560787767616,4566094700570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546), powerIntervalFromScaled (21030910309/34263296000:ℚ) (3501565109349,3518697373705)⟩,⟨powerIntervalFromScaled (31248324017383109/50000000000000000:ℚ) (5017214527172,5022342941092), powerIntervalFromScaled (642149216470893711/1000000000000000000:ℚ) (5220910126280,5225938674649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758), powerIntervalFromScaled (74862958831/102789888000:ℚ) (5058021595821,5074082373290)⟩,⟨powerIntervalFromScaled (23471399019458109/50000000000000000:ℚ) (3296829817500,3302253086244), powerIntervalFromScaled (488187557209993711/1000000000000000000:ℚ) (3491937606817,3497383956757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1268878788081,1281121371852), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (135197042593/205579776000:ℚ) (4061361304348,4078418222951), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (142035740232555453/250000000000000000:ℚ) (4362326879905,4367690709436), powerIntervalFromScaled (146167131141561227/250000000000000000:ℚ) (4549765572682,4555076006228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21030910309/34263296000:ℚ) (3501565109349,3518697373705), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (155887617660430453/250000000000000000:ℚ) (5000543667655,5005679719330), powerIntervalFromScaled (160162036016536227/250000000000000000:ℚ) (5203012706796,5208050508001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74862958831/102789888000:ℚ) (5058021595821,5074082373290), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396)⟩,⟨powerIntervalFromScaled (116585362144505453/250000000000000000:ℚ) (3265072360760,3270490279807), powerIntervalFromScaled (121250623854736227/250000000000000000:ℚ) (3458560383073,3464003955263)⟩⟩]))

private theorem secondLRLLRRChecked : secondLRLLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) true)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split secondLRLLRL secondLRLLRR

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondLRLLRLChecked secondLRLLRRChecked

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (137427830719/205579776000:ℚ) (4206808579026,4223785042281)⟩,⟨powerIntervalFromScaled (35442308332661841/62500000000000000:ℚ) (4350322094441,4355688942741), powerIntervalFromScaled (583488328754887163/1000000000000000000:ℚ) (4536296295146,4541610952771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (3787766753/6046464000:ℚ) (3658438644799,3675589128952)⟩,⟨powerIntervalFromScaled (38868532790968091/62500000000000000:ℚ) (4981093943241,4986238801783), powerIntervalFromScaled (638908384908587163/1000000000000000000:ℚ) (5182293909410,5187342308230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396), powerIntervalFromScaled (15232452541/20557977600:ℚ) (5248646299438,5264406451403)⟩,⟨powerIntervalFromScaled (28938424525649341/62500000000000000:ℚ) (3230954073936,3236365735544), powerIntervalFromScaled (481576361187487163/1000000000000000000:ℚ) (3422771072046,3428211135468)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (137427830719/205579776000:ℚ) (4206808579026,4223785042281), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160)⟩,⟨powerIntervalFromScaled (565796658362639621/1000000000000000000:ℚ) (4335918551989,4341288957507), powerIntervalFromScaled (291046633806102453/500000000000000000:ℚ) (4520391225324,4525710794645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3787766753/6046464000:ℚ) (3658438644799,3675589128952), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126)⟩,⟨powerIntervalFromScaled (620004936066039621/1000000000000000000:ℚ) (4958879253683,4964034033489), powerIntervalFromScaled (318465130517452453/500000000000000000:ℚ) (5158768436557,5163828719894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15232452541/20557977600:ℚ) (5248646299438,5264406451403), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319)⟩,⟨powerIntervalFromScaled (459448323046739621/1000000000000000000:ℚ) (3194503286596,3199907673061), powerIntervalFromScaled (238954747785502453/500000000000000000:ℚ) (3384598695838,3390034405724)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (278398192785262809/500000000000000000:ℚ) (4235093012743,4240486321585), powerIntervalFromScaled (7326297588599617/12500000000000000:ℚ) (4566163218203,4571468429627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (304855822404212809/500000000000000000:ℚ) (4838551552857,4843757494315), powerIntervalFromScaled (8004177276977117/12500000000000000:ℚ) (5199271786857,5204311510584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112)⟩,⟨powerIntervalFromScaled (222899413451912809/500000000000000000:ℚ) (3056223749469,3061594872986), powerIntervalFromScaled (5995279087170867/12500000000000000:ℚ) (3402412443787,3407850264253)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387)⟩,⟨powerIntervalFromScaled (553031538439311193/1000000000000000000:ℚ) (4193142015348,4198543811236), powerIntervalFromScaled (116390682935449861/200000000000000000:ℚ) (4518797745659,4524117802506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4066759204174,4083813564273)⟩,⟨powerIntervalFromScaled (604559587450711193/1000000000000000000:ℚ) (4778678985656,4783908740055), powerIntervalFromScaled (126979932863229861/200000000000000000:ℚ) (5134654400656,5139726700985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5741752514378,5756588591410)⟩,⟨powerIntervalFromScaled (437282084737011193/1000000000000000000:ℚ) (2970936116032,2976282127301), powerIntervalFromScaled (94159731786729861/200000000000000000:ℚ) (3310964142578,3316389646314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (548415284366383643/1000000000000000000:ℚ) (4141885843380,4147297164517), powerIntervalFromScaled (576952046363700251/1000000000000000000:ℚ) (4461930115344,4467267023885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4066759204174,4083813564273), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (598461534785583643/1000000000000000000:ℚ) (4708120504114,4713376894631), powerIntervalFromScaled (628519288481900251/1000000000000000000:ℚ) (5059119875280,5064228728683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5741752514378,5756588591410), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856)⟩,⟨powerIntervalFromScaled (427810996906583643/1000000000000000000:ℚ) (2876999379455,2882313528747), powerIntervalFromScaled (461019957461500251/1000000000000000000:ℚ) (3210549805241,3215957469912)⟩⟩])

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (131728333211350363/250000000000000000:ℚ) (3905806925279,3911249804556), powerIntervalFromScaled (290096982315362091/500000000000000000:ℚ) (4498765924076,4504092038586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323)⟩,⟨powerIntervalFromScaled (99072378505850363/250000000000000000:ℚ) (2571390248010,2576568471979), powerIntervalFromScaled (229690097581762091/500000000000000000:ℚ) (3193808274454,3199212516239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (512902969881911359/1000000000000000000:ℚ) (3754375007277,3759827078420), powerIntervalFromScaled (564848591337050551/1000000000000000000:ℚ) (4325262273971,4330635265662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323), powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203)⟩,⟨powerIntervalFromScaled (371844760879211359/1000000000000000000:ℚ) (2342049612335,2347090761518), powerIntervalFromScaled (433957280965850551/1000000000000000000:ℚ) (2937850420179,2943185718610)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (193431927642098207/500000000000000000:ℚ) (2482151706263,2487280352976), powerIntervalFromScaled (288122089145410807/500000000000000000:ℚ) (4453899909003,4459239110985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978)⟩,⟨powerIntervalFromScaled (205808355930298207/500000000000000000:ℚ) (2718626467112,2723876527168), powerIntervalFromScaled (309739229937410807/500000000000000000:ℚ) (4952701980444,4957859492916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8691954665438,8697623960919)⟩,⟨powerIntervalFromScaled (99940197133248207/500000000000000000:ℚ) (941948803980,945250756121), powerIntervalFromScaled (217427283346910807/500000000000000000:ℚ) (2946767835970,2952106075869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (235474768824112769/500000000000000000:ℚ) (3312521167723,3317946912190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8691954665438,8697623960919), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (129247266728212769/500000000000000000:ℚ) (1373712738479,1377757955832)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252681787428250551/1000000000000000000:ℚ) (1328626420698,1332604742406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012)⟩,⟨powerIntervalFromScaled (1409462147680591/62500000000000000:ℚ) (38337894621,38655165682), powerIntervalFromScaled (367129070348450551/1000000000000000000:ℚ) (2298598197197,2303609719579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (695369780470550551/1000000000000000000:ℚ) (5867929462768,5872564820914)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771)⟩,⟨powerIntervalFromScaled (57623729314425717/500000000000000000:ℚ) (419895613192,421872120495), powerIntervalFromScaled (72188829094536227/250000000000000000:ℚ) (1615999413073,1620368174679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16887153341748,16928551334949)⟩,⟨powerIntervalFromScaled (114474875775175717/500000000000000000:ℚ) (1149617439121,1153306951897), powerIntervalFromScaled (107069947123986227/250000000000000000:ℚ) (2881626327950,2886942151856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595)⟩,⟨powerIntervalFromScaled (277423187157775717/500000000000000000:ℚ) (4213347792992,4218745578288), powerIntervalFromScaled (192856363440136227/250000000000000000:ℚ) (6833254451881,6837109774332)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976)⟩,⟨powerIntervalFromScaled (199616505012286107/1000000000000000000:ℚ) (940124653488,943422920058), powerIntervalFromScaled (294621292938836511/1000000000000000000:ℚ) (1664396200408,1668822853619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16887153341748,16928551334949), powerIntervalFromScaled (6695239603/5139494400:ℚ) (17610425719283,17657056720293)⟩,⟨powerIntervalFromScaled (338179730835386107/1000000000000000000:ℚ) (2037619443227,2042426542925), powerIntervalFromScaled (447341199970536511/1000000000000000000:ℚ) (3071751274689,3077126587768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21089692326012,21163358600824)⟩,⟨powerIntervalFromScaled (678743426880586107/1000000000000000000:ℚ) (5663219712440,5667991480639), powerIntervalFromScaled (797971388023636511/1000000000000000000:ℚ) (7181034309077,7184557524840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (112931474167286957/500000000000000000:ℚ) (1126946764166,1130596874141), powerIntervalFromScaled (162495691063588939/500000000000000000:ℚ) (1922093792233,1926794924356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6695239603/5139494400:ℚ) (17610425719283,17657056720293), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (188751251431636957/500000000000000000:ℚ) (2394521957690,2399597293646), powerIntervalFromScaled (245673424232188939/500000000000000000:ℚ) (3525145454325,3530594098889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21089692326012,21163358600824), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (362714581768086957/500000000000000000:ℚ) (6243850454270,6248208038274), powerIntervalFromScaled (424741234982338939/500000000000000000:ℚ) (7871346134081,7874137406415)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030)⟩,⟨powerIntervalFromScaled (250856684351259007/1000000000000000000:ℚ) (1314569255873,1318526260030), powerIntervalFromScaled (177069194128859753/500000000000000000:ℚ) (2180249456881,2185174041105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19105553798367,19163439538567)⟩,⟨powerIntervalFromScaled (416005190147059007/1000000000000000000:ℚ) (2761261325661,2766529951577), powerIntervalFromScaled (267285585155709753/500000000000000000:ℚ) (3989379165735,3994813226061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566)⟩,⟨powerIntervalFromScaled (771314013420659007/1000000000000000000:ℚ) (6831806089381,6835662741053), powerIntervalFromScaled (450116405355659753/500000000000000000:ℚ) (8570878180544,8572836272755)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211)⟩,⟨powerIntervalFromScaled (58767820852280089/200000000000000000:ℚ) (1657916567840,1662335592554), powerIntervalFromScaled (175126007801179293/500000000000000000:ℚ) (2145232667300,2150129725313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19105553798367,19163439538567), powerIntervalFromScaled (14040131143/10278988800:ℚ) (19489488940557,19550355492980)⟩,⟨powerIntervalFromScaled (94586136298260089/200000000000000000:ℚ) (3332987616848,3338416425032), powerIntervalFromScaled (268944807789629293/500000000000000000:ℚ) (4025768915142,4031198321860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23153662994564,23244678200383)⟩,⟨powerIntervalFromScaled (167128112656360089/200000000000000000:ℚ) (7683870436819,7686869697245), powerIntervalFromScaled (453660943159779293/500000000000000000:ℚ) (8670092229639,8671925146324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (305838506647676459/1000000000000000000:ℚ) (1758198649829,1762731617661), powerIntervalFromScaled (90856973332339297/250000000000000000:ℚ) (2264676778894,2269664327255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14040131143/10278988800:ℚ) (19489488940557,19550355492980), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (492064874677776459/1000000000000000000:ℚ) (3532706698461,3538155800571), powerIntervalFromScaled (139595337055064297/250000000000000000:ℚ) (4252793696979,4258183239852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23153662994564,23244678200383), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952)⟩,⟨powerIntervalFromScaled (858482280078476459/1000000000000000000:ℚ) (7994009675786,7996661277937), powerIntervalFromScaled (232897319645689297/250000000000000000:ℚ) (9012461000120,9013849179775)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728)⟩,⟨powerIntervalFromScaled (254013078982341/800000000000000:ℚ) (1857575645690,1862213155043), powerIntervalFromScaled (376285289301596429/1000000000000000000:ℚ) (2383201756276,2388269862373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20269580200370,20336612249667)⟩,⟨powerIntervalFromScaled (408789268873861/800000000000000:ℚ) (3733810360601,3739262990230), powerIntervalFromScaled (578665831495496429/1000000000000000000:ℚ) (4481390724827,4486721986682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24008042834259,24106498065353)⟩,⟨powerIntervalFromScaled (704892904287461/800000000000000:ℚ) (8305154361490,8307439285361), powerIntervalFromScaled (955654413064096429/1000000000000000000:ℚ) (9356117526567,9357039944180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (10277206092661593/31250000000000000:ℚ) (1955851206257,1960584340736), powerIntervalFromScaled (97205486141929393/250000000000000000:ℚ) (2500607441694,2505746726125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20269580200370,20336612249667), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616)⟩,⟨powerIntervalFromScaled (16552936231574093/31250000000000000:ℚ) (3936087546198,3941527533141), powerIntervalFromScaled (149685250011079393/250000000000000000:ℚ) (4711346786724,4716601993289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24008042834259,24106498065353), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320)⟩,⟨powerIntervalFromScaled (14117815981238609/15625000000000000:ℚ) (8617121293802,8619021252616), powerIntervalFromScaled (244878796828679393/250000000000000000:ℚ) (9700872310630,9701308712883)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520)⟩,⟨powerIntervalFromScaled (67979852423148569/200000000000000000:ℚ) (2052839512573,2057659836908), powerIntervalFromScaled (80207131810452601/200000000000000000:ℚ) (2616703297245,2621904927969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21066000919831,21139473409092)⟩,⟨powerIntervalFromScaled (109637037784628569/200000000000000000:ℚ) (4139336256069,4144748026582), powerIntervalFromScaled (123720969121892601/200000000000000000:ℚ) (4942457064013,4947619083417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843)⟩,⟨powerIntervalFromScaled (185150543451768569/200000000000000000:ℚ) (8929732540490,8931229975559), powerIntervalFromScaled (200633911316912601/200000000000000000:ℚ) (10046471899681,10046540999039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224)⟩,⟨powerIntervalFromScaled (72310986307200389/200000000000000000:ℚ) (2247572332235,2252547507067), powerIntervalFromScaled (198191808543467309/500000000000000000:ℚ) (2572286229716,2577464927910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21066000919831,21139473409092), powerIntervalFromScaled (146248178863/102789888000:ℚ) (21267662422729,21342788415607)⟩,⟨powerIntervalFromScaled (115482606375380389/200000000000000000:ℚ) (4467162109549,4472497512307), powerIntervalFromScaled (308909892662617309/500000000000000000:ℚ) (4933256389932,4938422430089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25099241174962,25207406473942)⟩,⟨powerIntervalFromScaled (191741267421740389/200000000000000000:ℚ) (9399991618531,9400853214317), powerIntervalFromScaled (502140795579367309/500000000000000000:ℚ) (10062792703197,10062886145910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (366939321426788077/1000000000000000000:ℚ) (2296855238780,2301865547502), powerIntervalFromScaled (100532292810404429/250000000000000000:ℚ) (2627179103421,2632385979249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146248178863/102789888000:ℚ) (21267662422729,21342788415607), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (586624667247088077/1000000000000000000:ℚ) (4572118523833,4577421817081), powerIntervalFromScaled (156865074189079429/250000000000000000:ℚ) (5046617464942,5051732208186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25099241174962,25207406473942), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738)⟩,⟨powerIntervalFromScaled (969782542470388077/1000000000000000000:ℚ) (9559769660334,9560407209058), powerIntervalFromScaled (253955103381504429/250000000000000000:ℚ) (10232637847532,10232986945794)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117)⟩,⟨powerIntervalFromScaled (372241403032567341/1000000000000000000:ℚ) (2345716160288,2350759754478), powerIntervalFromScaled (407792628388456177/1000000000000000000:ℚ) (2681647524553,2686880679817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21674057490282,21752542963913)⟩,⟨powerIntervalFromScaled (595781462354467341/1000000000000000000:ℚ) (4677216217652,4682483782954), powerIntervalFromScaled (637046710268056177/1000000000000000000:ℚ) (5160152401883,5165211990463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25542961067360,25655139357745)⟩,⟨powerIntervalFromScaled (980805023097867341/1000000000000000000:ℚ) (9719621542319,9720030987465), powerIntervalFromScaled (1027306349651256177/1000000000000000000:ℚ) (10402598101484,10403207221444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925)⟩,⟨powerIntervalFromScaled (75492188937952449/200000000000000000:ℚ) (2394135181132,2399210271377), powerIntervalFromScaled (20668686758386959/50000000000000000:ℚ) (2735670899082,2740928499356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21674057490282,21752542963913), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21878792323508,21958983888145)⟩,⟨powerIntervalFromScaled (120976641414552449/200000000000000000:ℚ) (4782432808509,4787661102403), powerIntervalFromScaled (32328939794486959/50000000000000000:ℚ) (5273838330662,5278838985213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25542961067360,25655139357745), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222)⟩,⟨powerIntervalFromScaled (198354712956112449/200000000000000000:ℚ) (9879526705708,9879704080539), powerIntervalFromScaled (51936958259871959/50000000000000000:ℚ) (10572652346798,10573525761549)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809)⟩,⟨powerIntervalFromScaled (76519543496218061/200000000000000000:ℚ) (2442092872314,2447197727599), powerIntervalFromScaled (418872241225781591/1000000000000000000:ℚ) (2789229104305,2794509378313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21878792323508,21958983888145), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22084552864747,22166468163081)⟩,⟨powerIntervalFromScaled (122785938784978061/200000000000000000:ℚ) (4887746324572,4892931878352), powerIntervalFromScaled (656056326552981591/1000000000000000000:ℚ) (5387652780456,5392590799787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25990825562679,26107091185191)⟩,⟨powerIntervalFromScaled (200537591197858061/200000000000000000:ℚ) (10039406286713,10039464859543), powerIntervalFromScaled (1050118628763981591/1000000000000000000:ℚ) (10742779730478,10743921620408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (193825747585635397/500000000000000000:ℚ) (2489570276430,2494703223501), powerIntervalFromScaled (53035987392976687/125000000000000000:ℚ) (2842302474864,2847603713832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22084552864747,22166468163081), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (311460359009885397/500000000000000000:ℚ) (4993135190238,4998274609713), powerIntervalFromScaled (83184884752664187/125000000000000000:ℚ) (5501573666094,5506445426957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25990825562679,26107091185191), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456)⟩,⟨powerIntervalFromScaled (506773993906485397/500000000000000000:ℚ) (10199117665387,10199415974202), powerIntervalFromScaled (132680563977014187/125000000000000000:ℚ) (10912959658464,10914374111617)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141)⟩,⟨powerIntervalFromScaled (196311027072812589/500000000000000000:ℚ) (2536548893625,2541708316324), powerIntervalFromScaled (107405116092613739/250000000000000000:ℚ) (2894871789667,2900192346647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22499153582169,22584569501679)⟩,⟨powerIntervalFromScaled (315928038495812589/500000000000000000:ℚ) (5098578212535,5103668177777), powerIntervalFromScaled (168711707206063739/250000000000000000:ℚ) (5615579275224,5620381232068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620)⟩,⟨powerIntervalFromScaled (512176726948362589/500000000000000000:ℚ) (10358818530693,10359360275203), powerIntervalFromScaled (268179147154588739/250000000000000000:ℚ) (11083171789601,11084862802039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438), powerIntervalFromScaled (171/256:ℚ) (4199771982117,4216752882436)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20151116487144,20217203008067)⟩,⟨powerIntervalFromScaled (100869988706693679/250000000000000000:ℚ) (2640137947451,2645351225980), powerIntervalFromScaled (426360868264829069/1000000000000000000:ℚ) (2862701687501,2868010592325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22499153582169,22584569501679), powerIntervalFromScaled (300941832907/205579776000:ℚ) (22603445807928,22689747997433)⟩,⟨powerIntervalFromScaled (161676588104368679/250000000000000000:ℚ) (5275364996313,5280364834586), powerIntervalFromScaled (673615367201429069/1000000000000000000:ℚ) (5600549902862,5605361259565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620), powerIntervalFromScaled (21632152581/13705318400:ℚ) (26556491710601,26677971691190)⟩,⟨powerIntervalFromScaled (260268732964993679/250000000000000000:ℚ) (10607502601428,10608430683641), powerIntervalFromScaled (1072437736577129069/1000000000000000000:ℚ) (11078950951119,11080635058359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4199771982117,4216752882436), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20151116487144,20217203008067), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (3171342667486577/7812500000000000:ℚ) (2663712311289,2668936996032), powerIntervalFromScaled (428935041045948027/1000000000000000000:ℚ) (2888097602937,2893415750506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300941832907/205579776000:ℚ) (22603445807928,22689747997433), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330)⟩,⟨powerIntervalFromScaled (5087224949349077/7812500000000000:ℚ) (5328814345979,5333785194950), powerIntervalFromScaled (678224706081648027/1000000000000000000:ℚ) (5656870355448,5661646181463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21632152581/13705318400:ℚ) (26556491710601,26677971691190), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095)⟩,⟨powerIntervalFromScaled (32702168243249433/31250000000000000:ℚ) (10688128230891,10689183436710), powerIntervalFromScaled (1077999982058148027/1000000000000000000:ℚ) (11163240132071,11165062585896)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869)⟩,⟨powerIntervalFromScaled (51045357322585651/125000000000000000:ℚ) (2687151420786,2692387139752), powerIntervalFromScaled (431488285205796409/1000000000000000000:ℚ) (2913357496246,2918684508793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330), powerIntervalFromScaled (302241136781/205579776000:ℚ) (22812801259786,22900889375945)⟩,⟨powerIntervalFromScaled (81951153340510651/125000000000000000:ℚ) (5382266243006,5387207307539), powerIntervalFromScaled (682820150813396409/1000000000000000000:ℚ) (5713199377161,5717938836815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095), powerIntervalFromScaled (325781592589/205579776000:ℚ) (26784575545679,26908174166674)⟩,⟨powerIntervalFromScaled (131481262525298151/125000000000000000:ℚ) (10768741374066,10769924587268), powerIntervalFromScaled (1083548629886296409/1000000000000000000:ℚ) (11247525044369,11249486783387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669)⟩,⟨powerIntervalFromScaled (410772919157146897/1000000000000000000:ℚ) (2710453118054,2715699506219), powerIntervalFromScaled (434020571294499/1000000000000000:ℚ) (2938479130695,2943814637823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302241136781/205579776000:ℚ) (22812801259786,22900889375945), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22917864640924,23006852427702)⟩,⟨powerIntervalFromScaled (660039627561146897/1000000000000000000:ℚ) (5435718169436,5440628663636), powerIntervalFromScaled (687401674797799/1000000000000000:ℚ) (5769534388731,5774236655897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (26784575545679,26908174166674), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128)⟩,⟨powerIntervalFromScaled (1057217056150446897/1000000000000000000:ℚ) (10849339655454,10850651748830), powerIntervalFromScaled (1089083652940399/1000000000000000:ℚ) (11331803242201,11333905193723)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (175/256:ℚ) (4413832816135,4430654633791)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20489904109102,20558703351198)⟩,⟨powerIntervalFromScaled (413162016222022721/1000000000000000000:ℚ) (2733615270770,2738871970028), powerIntervalFromScaled (218265935013077731/500000000000000000:ℚ) (2963460294848,2968803933478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22917864640924,23006852427702), powerIntervalFromScaled (20236029377/13705318400:ℚ) (23023185228657,23113077166868)⟩,⟨powerIntervalFromScaled (664455971694422721/1000000000000000000:ℚ) (5489167628300,5494046775494), powerIntervalFromScaled (345984625796577731/500000000000000000:ℚ) (5825872831664,5830537089739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27013698754416,27139434893528)⟩,⟨powerIntervalFromScaled (1062570226810422721/1000000000000000000:ℚ) (10929920714124,10931362549511), powerIntervalFromScaled (547302512129577731/500000000000000000:ℚ) (11416072294309,11418315374365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4413832816135,4430654633791), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20489904109102,20558703351198), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (51941265372396327/125000000000000000:ℚ) (2756635771855,2761902430967), powerIntervalFromScaled (87804430455194437/200000000000000000:ℚ) (2988298802240,2993650216565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20236029377/13705318400:ℚ) (23023185228657,23113077166868), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (83607279366833827/125000000000000000:ℚ) (5542612143305,5547459176021), powerIntervalFromScaled (139304570982654437/200000000000000000:ℚ) (5882212167925,5886837609813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27013698754416,27139434893528), powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808)⟩,⟨powerIntervalFromScaled (133488698438821327/125000000000000000:ℚ) (11010482203566,11012054631868), powerIntervalFromScaled (220022543407614437/200000000000000000:ℚ) (11500329783806,11502714897174)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (177/256:ℚ) (4523000099057,4539722058190)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20660426696772,20730601348274)⟩,⟨powerIntervalFromScaled (41787721278027189/100000000000000000:ℚ) (2779512539152,2784788813702), powerIntervalFromScaled (88298277815892027/200000000000000000:ℚ) (3012992491086,3018351332524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (304839744529/205579776000:ℚ) (23234598332409,23326312043740)⟩,⟨powerIntervalFromScaled (67324639323447189/100000000000000000:ℚ) (5596049258510,5600863418453), powerIntervalFromScaled (140212491725212027/200000000000000000:ℚ) (5938549879638,5943135707726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27243861916164,27371754503771)⟩,⟨powerIntervalFromScaled (107323511372317189/100000000000000000:ℚ) (11091021791529,11092725652745), powerIntervalFromScaled (221121340925832027/200000000000000000:ℚ) (11584573308047,11587101348278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4523000099057,4539722058190), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20660426696772,20730601348274), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008)⟩,⟨powerIntervalFromScaled (52525407390454961/125000000000000000:ℚ) (2802243515134,2807529067480), powerIntervalFromScaled (443939551630241167/1000000000000000000:ℚ) (3037539223976,3042905151120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304839744529/205579776000:ℚ) (23234598332409,23326312043740), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23340691002329,23433322349216)⟩,⟨powerIntervalFromScaled (84702552835917461/125000000000000000:ℚ) (5649476538021,5654257076059), powerIntervalFromScaled (705588036751041167/1000000000000000000:ℚ) (5994883468770,5999428894915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27243861916164,27371754503771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088)⟩,⟨powerIntervalFromScaled (134818347632854961/125000000000000000:ℚ) (11171537159866,11173373283115), powerIntervalFromScaled (1111086960538241167/1000000000000000000:ℚ) (11668800478465,11671472327902)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (179/256:ℚ) (4633595209560,4650203519646)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20831702346954,20903265155845)⟩,⟨powerIntervalFromScaled (211254117826020113/500000000000000000:ℚ) (2824826666598,2830121165821), powerIntervalFromScaled (446366611278294797/1000000000000000000:ℚ) (3061936887596,3067309566165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23340691002329,23433322349216), powerIntervalFromScaled (306139048403/205579776000:ℚ) (23447041186642,23540594677647)⟩,⟨powerIntervalFromScaled (340990149762970113/500000000000000000:ℚ) (5702891565696,5707637741832), powerIntervalFromScaled (710099563458494797/1000000000000000000:ℚ) (6051210456858,6055714702362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27475065608296,27605133627294)⟩,⟨powerIntervalFromScaled (541922282642670113/500000000000000000:ℚ) (11252026004387,11253995207935), powerIntervalFromScaled (1116553458423194797/1000000000000000000:ℚ) (11753008920414,11755825450224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4633595209560,4650203519646), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20831702346954,20903265155845), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (424792116151288487/1000000000000000000:ℚ) (2847259984382,2852563106238), powerIntervalFromScaled (11219313488203209/25000000000000000:ℚ) (3086183392442,3091562495232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306139048403/205579776000:ℚ) (23447041186642,23540594677647), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541)⟩,⟨powerIntervalFromScaled (686326000120088487/1000000000000000000:ℚ) (5756291944842,5761003028197), powerIntervalFromScaled (17864925326680709/25000000000000000:ℚ) (6107528384712,6111990680300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27475065608296,27605133627294), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796)⟩,⟨powerIntervalFromScaled (1089128442285488487/1000000000000000000:ℚ) (11332486034706,11334589125994), powerIntervalFromScaled (28050154302318209/25000000000000000:ℚ) (11837196273041,11840158343233)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (181/256:ℚ) (4745620556193,4762101244302)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (34211119339/24185856000:ℚ) (21003731466490,21076695217200)⟩,⟨powerIntervalFromScaled (213527437274503881/500000000000000000:ℚ) (2869541483093,2874852909959), powerIntervalFromScaled (451157308037836551/1000000000000000000:ℚ) (3110276672562,3115661879397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541), powerIntervalFromScaled (102479450759/68526592000:ℚ) (23660514404702,23755925737254)⟩,⟨powerIntervalFromScaled (345328750488003881/500000000000000000:ℚ) (5809675297942,5814350566732), powerIntervalFromScaled (719080360043236551/1000000000000000000:ℚ) (6163834812140,6168254397946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27707310406226,27839572891868)⟩,⟨powerIntervalFromScaled (547199194048103881/500000000000000000:ℚ) (11412914974106,11415152749770), powerIntervalFromScaled (1127445075504636551/1000000000000000000:ℚ) (11921360189131,11924468648587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4745620556193,4762101244302), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (21003731466490,21076695217200), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178)⟩,⟨powerIntervalFromScaled (429296484912912577/1000000000000000000:ℚ) (2891669200827,2896988621656), powerIntervalFromScaled (453520888616471583/1000000000000000000:ℚ) (3134214685285,3139605682964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102479450759/68526592000:ℚ) (23660514404702,23755925737254), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23767637591226,23863984634992)⟩,⟨powerIntervalFromScaled (694974778734112577/1000000000000000000:ℚ) (5863039266370,5867678007883), powerIntervalFromScaled (723549578997871583/1000000000000000000:ℚ) (6220127317681,6224503443222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27707310406226,27839572891868), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655)⟩,⟨powerIntervalFromScaled (1099654378886512577/1000000000000000000:ℚ) (11493310559385,11495683805289), powerIntervalFromScaled (1132870142764171583/1000000000000000000:ℚ) (12005498334976,12008754021471)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (183/256:ℚ) (4859078524737,4875417437011)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21176514460876,21250891974181)⟩,⟨powerIntervalFromScaled (431516921449206541/1000000000000000000:ℚ) (2913641198917,2918968309182), powerIntervalFromScaled (113965813305787913/250000000000000000:ℚ) (3157995410969,3163391893217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23767637591226,23863984634992), powerIntervalFromScaled (308737656151/205579776000:ℚ) (23875018597700,23972305888813)⟩,⟨powerIntervalFromScaled (699277810168306541/1000000000000000000:ℚ) (5916381510131,5920983020705), powerIntervalFromScaled (182001161171587913/250000000000000000:ℚ) (6276403498339,6280735422493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655), powerIntervalFromScaled (110759370653/68526592000:ℚ) (27940596883420,28075072923170)⟩,⟨powerIntervalFromScaled (1104896390960606541/1000000000000000000:ℚ) (11573670540727,11576180031987), powerIntervalFromScaled (284570337030512913/250000000000000000:ℚ) (12089608390225,12093012130454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4859078524737,4875417437011), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21176514460876,21250891974181), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (433716158501314197/1000000000000000000:ℚ) (2935455561673,2940790063318), powerIntervalFromScaled (458184373965233247/1000000000000000000:ℚ) (3181616852759,3187018520173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (23875018597700,23972305888813), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (703566572183714197/1000000000000000000:ℚ) (5969699707583,5974263292584), powerIntervalFromScaled (732445532006533247/1000000000000000000:ℚ) (6332660969331,6336947960318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (27940596883420,28075072923170), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296)⟩,⟨powerIntervalFromScaled (1110124400755714197/1000000000000000000:ℚ) (11653992681556,11656639182568), powerIntervalFromScaled (1143678665973533247/1000000000000000000:ℚ) (12173688047764,12177240657368)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (185/256:ℚ) (4973971478668,4990154281769)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21350051734275,21425855867191)⟩,⟨powerIntervalFromScaled (435894170548291639/1000000000000000000:ℚ) (2957110396137,2962451997523), powerIntervalFromScaled (460484223096543001/1000000000000000000:ℚ) (3205077036340,3210483596340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24090554374531,24189735796190)⟩,⟨powerIntervalFromScaled (707841041815891639/1000000000000000000:ℚ) (6022991555197,6027516528993), powerIntervalFromScaled (736872215996443001/1000000000000000000:ℚ) (6388897363827,6393138699184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28174925611412,28311634344788)⟩,⟨powerIntervalFromScaled (1115338384841291639/1000000000000000000:ℚ) (11734274758412,11737059022876), powerIntervalFromScaled (1149062070856243001/1000000000000000000:ℚ) (12257735013569,12261437297159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4973971478668,4990154281769), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21350051734275,21425855867191), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942)⟩,⟨powerIntervalFromScaled (13689091631353819/31250000000000000:ℚ) (2978603831845,2983952247699), powerIntervalFromScaled (115690693254072077/250000000000000000:ℚ) (3228374009710,3233785176485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24090554374531,24189735796190), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24198709296561,24298844615120)⟩,⟨powerIntervalFromScaled (22253162382153819/31250000000000000:ℚ) (6076254767292,6080740453234), powerIntervalFromScaled (185321167958522077/250000000000000000:ℚ) (6445110332719,6449305299280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28174925611412,28311634344788), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271)⟩,⟨powerIntervalFromScaled (1094275703043967/976562500000000:ℚ) (11814514560809,11817437331757), powerIntervalFromScaled (288607884362297077/250000000000000000:ℚ) (12341747006590,12345599757774)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (187/256:ℚ) (5090301759606,5106313942143)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21524343689522,21601587335205)⟩,⟨powerIntervalFromScaled (440186418212676033/1000000000000000000:ℚ) (2999934020592,3005288971955), powerIntervalFromScaled (465019996267227481/1000000000000000000:ℚ) (3251505842952,3256921337408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24198709296561,24298844615120), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24307122341889,24408216120881)⟩,⟨powerIntervalFromScaled (716347012714576033/1000000000000000000:ℚ) (6129487075801,6133932806198), powerIntervalFromScaled (745682874834827481/1000000000000000000:ℚ) (6501297544370,6505445438244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28410297159815,28549257778244)⟩,⟨powerIntervalFromScaled (1125724182812076033/1000000000000000000:ℚ) (11894709891115,11897771900940), powerIntervalFromScaled (1159787040571127481/1000000000000000000:ℚ) (12425721758618,12429725760025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5090301759606,5106313942143), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21524343689522,21601587335205), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (221150301726972017/500000000000000000:ℚ) (3021099136210,3026460350379), powerIntervalFromScaled (233627932766995493/500000000000000000:ℚ) (3274470628012,3279890177717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24307122341889,24408216120881), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791)⟩,⟨powerIntervalFromScaled (360289234345322017/500000000000000000:ℚ) (6182686230033,6187091346125), powerIntervalFromScaled (375033400225045493/500000000000000000:ℚ) (6557456684386,6561556810933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28410297159815,28549257778244), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074)⟩,⟨powerIntervalFromScaled (565447975241622017/500000000000000000:ℚ) (11974858564420,11978060534902), powerIntervalFromScaled (582564277589195493/500000000000000000:ℚ) (12509657014151,12513813037458)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21699390728136,21778086815780)⟩,⟨powerIntervalFromScaled (17775738517394877/40000000000000000:ℚ) (3042097374345,3047464584825), powerIntervalFromScaled (469470353642266521/1000000000000000000:ℚ) (3297266478493,3302689817626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24524723104287,24627747522026)⟩,⟨powerIntervalFromScaled (28991821667982877/40000000000000000:ℚ) (6235849996434,6240213848373), powerIntervalFromScaled (754436424266866521/1000000000000000000:ℚ) (6613585455399,6617637129205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004)⟩,⟨powerIntervalFromScaled (45442144000558877/40000000000000000:ℚ) (12054958408418,12058301050748), powerIntervalFromScaled (1170456056364666521/1000000000000000000:ℚ) (12593550530290,12597859336247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21699390728136,21778086815780), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129)⟩,⟨powerIntervalFromScaled (111616242948058131/250000000000000000:ℚ) (3062926952249,3068299898696), powerIntervalFromScaled (58957929194599339/125000000000000000:ℚ) (3319891529438,3325318398733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24524723104287,24627747522026), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24633910971944,24737907581613)⟩,⟨powerIntervalFromScaled (182249552351833131/250000000000000000:ℚ) (6288976158366,6293298105187), powerIntervalFromScaled (94848965250649339/125000000000000000:ℚ) (6669681576832,6673684121688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148)⟩,⟨powerIntervalFromScaled (285299277153183131/250000000000000000:ℚ) (12135007263277,12138491278088), powerIntervalFromScaled (146971189919836839/125000000000000000:ℚ) (12677400076604,12681862415060)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21875193250330,21955354745065)⟩,⟨powerIntervalFromScaled (448515105289821449/1000000000000000000:ℚ) (3083586108566,3088964536731), powerIntervalFromScaled (236917539189988789/500000000000000000:ℚ) (3342343937136,3347774083827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24633910971944,24737907581613), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24743357264071,24848330656435)⟩,⟨powerIntervalFromScaled (733186449601921449/1000000000000000000:ℚ) (6342062515885,6346341925486), powerIntervalFromScaled (381566334758488789/500000000000000000:ℚ) (6725742784685,6729695533564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148), powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495)⟩,⟨powerIntervalFromScaled (1146326453611621449/1000000000000000000:ℚ) (12215002981521,12218629058915), powerIntervalFromScaled (590534459761488789/500000000000000000:ℚ) (12761203435015,12765820044946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21875193250330,21955354745065), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (90108767763593547/200000000000000000:ℚ) (3104073103139,3109456764816), powerIntervalFromScaled (118996315337722287/250000000000000000:ℚ) (3364621878922,3370055056692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24743357264071,24848330656435), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (147472048038413547/200000000000000000:ℚ) (6395106885523,6399343134635), powerIntervalFromScaled (191864810696322287/250000000000000000:ℚ) (6781766831335,6785669126366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907)⟩,⟨powerIntervalFromScaled (230288322493133547/200000000000000000:ℚ) (12294943427920,12298712247495), powerIntervalFromScaled (296588558088197287/250000000000000000:ℚ) (12844958399691,12849730009222)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22051751655017,22133391557811)⟩,⟨powerIntervalFromScaled (452551147891642299/1000000000000000000:ℚ) (3124386216808,3129774869778), powerIntervalFromScaled (9562279116864657/20000000000000000:ℚ) (3386723552987,3392159521909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (105078058507/68526592000:ℚ) (24963025421438,25069966178600)⟩,⟨powerIntervalFromScaled (741519559206442299/1000000000000000000:ℚ) (6448107100081,6452299574248), powerIntervalFromScaled (15435428358442657/20000000000000000:ℚ) (6837751485317,6841602677762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119)⟩,⟨powerIntervalFromScaled (1156542562750842299/1000000000000000000:ℚ) (12374826479364,12378738710240), powerIntervalFromScaled (23832508669480657/20000000000000000:ℚ) (12928662776913,12933590103347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22051751655017,22133391557811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961)⟩,⟨powerIntervalFromScaled (1818148032598521/4000000000000000:ℚ) (3144523751225,3149917159200), powerIntervalFromScaled (480221135364764897/1000000000000000000:ℚ) (3408647178199,3414085704680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (24963025421438,25069966178600), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25073247436193,25181178788990)⟩,⟨powerIntervalFromScaled (2982657539166921/4000000000000000:ℚ) (6501061008420,6505209101972), powerIntervalFromScaled (776069171167664897/1000000000000000000:ℚ) (6893694531128,6897493981359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744)⟩,⟨powerIntervalFromScaled (4646517128653321/4000000000000000:ℚ) (12454650024759,12458706325606), powerIntervalFromScaled (1196882498643064897/1000000000000000000:ℚ) (13012314384987,13017398134832)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22229066339821,22312197687379)⟩,⟨powerIntervalFromScaled (45650139535299043/100000000000000000:ℚ) (3164484028670,3169881961236), powerIntervalFromScaled (96461354711052889/200000000000000000:ℚ) (3430390993911,3435831850642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25073247436193,25181178788990), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25183728174453,25292654740714)⟩,⟨powerIntervalFromScaled (74979469521199043/100000000000000000:ℚ) (6553966475263,6558069591288), powerIntervalFromScaled (156070495777752889/200000000000000000:ℚ) (6949593769036,6953340846508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267)⟩,⟨powerIntervalFromScaled (116670174851819043/100000000000000000:ℚ) (12534411964911,12538612983978), powerIntervalFromScaled (240425080748812889/200000000000000000:ℚ) (13095911054113,13101151923107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22229066339821,22312197687379), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (91688857076822991/200000000000000000:ℚ) (3184265391870,3189667624431), powerIntervalFromScaled (484370844185856979/1000000000000000000:ℚ) (3451953259803,3457396225696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25183728174453,25292654740714), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (150782093769462991/200000000000000000:ℚ) (6606821380998,6610878931320), powerIntervalFromScaled (784621317577656979/1000000000000000000:ℚ) (7005447014877,7009141098107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052)⟩,⟨powerIntervalFromScaled (234351987949602991/200000000000000000:ℚ) (12614110212417,12618456587561), powerIntervalFromScaled (1207354124789056979/1000000000000000000:ℚ) (13179450626297,13184849299434)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22407137701088,22491773565754)⟩,⟨powerIntervalFromScaled (460365654245375987/1000000000000000000:ℚ) (3203866203825,3209272517551), powerIntervalFromScaled (243206660578485851/500000000000000000:ℚ) (3473332255694,3478777115830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25405466119064,25516396992690)⟩,⟨powerIntervalFromScaled (758011684192275987/1000000000000000000:ℚ) (6659623621483,6663635026635), powerIntervalFromScaled (394437831925285851/500000000000000000:ℚ) (7061252099877,7064892576414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334)⟩,⟨powerIntervalFromScaled (1176803833901775987/1000000000000000000:ℚ) (12693742691559,12698235050267), powerIntervalFromScaled (606284318957485851/500000000000000000:ℚ) (13262930955217,13268488106776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22407137701088,22491773565754), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363)⟩,⟨powerIntervalFromScaled (18490619122307411/40000000000000000:ℚ) (3223284847640,3228695029402), powerIntervalFromScaled (488434178497590459/1000000000000000000:ℚ) (3494526281390,3499972826959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25405466119064,25516396992690), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855)⟩,⟨powerIntervalFromScaled (30483932794211411/40000000000000000:ℚ) (6712371107863,6716335797061), powerIntervalFromScaled (793115494446790459/1000000000000000000:ℚ) (7117006870462,7120593136868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231)⟩,⟨powerIntervalFromScaled (47273336365755411/40000000000000000:ℚ) (12773307338200,12777946297623), powerIntervalFromScaled (1217768919384390459/1000000000000000000:ℚ) (13346349906156,13352066199725)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22585966133890,22672119623548)⟩,⟨powerIntervalFromScaled (464143733059792003/1000000000000000000:ℚ) (3242519726362,3247933568681), powerIntervalFromScaled (490433390364143433/1000000000000000000:ℚ) (3515533656521,3520981684769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25628239849120,25741193582178)⟩,⟨powerIntervalFromScaled (766170354557192003/1000000000000000000:ℚ) (6765061766386,6768979177502), powerIntervalFromScaled (797340786227143433/1000000000000000000:ℚ) (7172709188085,7176240649904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733)⟩,⟨powerIntervalFromScaled (1186848643752492003/1000000000000000000:ℚ) (12852802099672,12857588266650), powerIntervalFromScaled (1222954945582643433/1000000000000000000:ℚ) (13429705355870,13435581444373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22585966133890,22672119623548), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (466000395607016793/1000000000000000000:ℚ) (3261569262819,3266986563808), powerIntervalFromScaled (492410931038555917/1000000000000000000:ℚ) (3536352720379,3541802034546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25628239849120,25741193582178), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (770227767130016793/1000000000000000000:ℚ) (6817693538220,6821563117758), powerIntervalFromScaled (801551516172655917/1000000000000000000:ℚ) (7228356929044,7231833000779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709)⟩,⟨powerIntervalFromScaled (1191849516119216793/1000000000000000000:ℚ) (12932224934690,12937158905781), powerIntervalFromScaled (1228126693017155917/1000000000000000000:ℚ) (13512995192494,13519031718222)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22765552032040,22853236290016)⟩,⟨powerIntervalFromScaled (93567088433964803/200000000000000000:ℚ) (3280431899465,3285852462768), powerIntervalFromScaled (494366774927558931/1000000000000000000:ℚ) (3556981831772,3562432241037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25852049956385,25967045154579)⟩,⟨powerIntervalFromScaled (154854107303244803/200000000000000000:ℚ) (6870264379286,6874085582352), powerIntervalFromScaled (805747661383858931/1000000000000000000:ℚ) (7283947984315,7287368089405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907)⟩,⟨powerIntervalFromScaled (239367200949384803/200000000000000000:ℚ) (13011573813235,13016656174742), powerIntervalFromScaled (1233284138316658931/1000000000000000000:ℚ) (13596217315457,13602414910089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22765552032040,22853236290016), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275)⟩,⟨powerIntervalFromScaled (93929769866583927/200000000000000000:ℚ) (3299106098231,3304529732967), powerIntervalFromScaled (496300896561597687/1000000000000000000:ℚ) (3577419368879,3582870688300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25852049956385,25967045154579), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451)⟩,⟨powerIntervalFromScaled (155659728353483927/200000000000000000:ℚ) (6922772260081,6926544550360), powerIntervalFromScaled (809929199079197687/1000000000000000000:ℚ) (7339480259387,7342843830175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951)⟩,⟨powerIntervalFromScaled (240361617649963927/200000000000000000:ℚ) (13090846716471,13096078044471), powerIntervalFromScaled (1238427258229197687/1000000000000000000:ℚ) (13679369635368,13685728920000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275), powerIntervalFromScaled (606127698149/411159552000:ℚ) (22945895788093,23035123993061)⟩,⟨powerIntervalFromScaled (471440593794297987/1000000000000000000:ℚ) (3317590340378,3323016861082), powerIntervalFromScaled (498213270593229437/1000000000000000000:ℚ) (3597663729097,3603115779557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26076897030555,26193952353068)⟩,⟨powerIntervalFromScaled (782312062043197987/1000000000000000000:ℚ) (6975215165512,6978938015240), powerIntervalFromScaled (814096106593929437/1000000000000000000:ℚ) (7394951674090,7398258151805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345)⟩,⟨powerIntervalFromScaled (1206765745351497987/1000000000000000000:ℚ) (13170041636638,13175422497010), powerIntervalFromScaled (1243556029621629437/1000000000000000000:ℚ) (13762450073928,13768971659104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (22945895788093,23035123993061), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653)⟩,⟨powerIntervalFromScaled (236605326181950657/500000000000000000:ℚ) (3335883126355,3341312352920), powerIntervalFromScaled (125025967949039369/250000000000000000:ℚ) (3617713328913,3623165937055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26076897030555,26193952353068), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (393155388305050657/500000000000000000:ℚ) (7027591094734,7031263984669), powerIntervalFromScaled (204562090344739369/250000000000000000:ℚ) (7450360162443,7453608997166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473)⟩,⟨powerIntervalFromScaled (605854477442000657/500000000000000000:ℚ) (13249156576959,13254687525412), powerIntervalFromScaled (312167607369539369/250000000000000000:ℚ) (13845456563841,13852141049574)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23126997793363,23217783159245)⟩,⟨powerIntervalFromScaled (94991800392526077/200000000000000000:ℚ) (3353982975659,3359414733277), powerIntervalFromScaled (501972675064141759/1000000000000000000:ℚ) (3637566603759,3643019601933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26302781659273,26421915818603)⟩,⟨powerIntervalFromScaled (158058952968126077/200000000000000000:ℚ) (7079898060986,7083520480383), powerIntervalFromScaled (822385940999941759/1000000000000000000:ℚ) (7505703672492,7508894323137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596)⟩,⟨powerIntervalFromScaled (243327539157406077/200000000000000000:ℚ) (13328189551551,13333871133654), powerIntervalFromScaled (1253770434899241759/1000000000000000000:ℚ) (13928387048713,13935235024516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23126997793363,23217783159245), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949)⟩,⟨powerIntervalFromScaled (238342809810664787/500000000000000000:ℚ) (3371888426704,3377322545807), powerIntervalFromScaled (251909827704803683/500000000000000000:ℚ) (3657222007886,3662675234086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26302781659273,26421915818603), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212)⟩,⟨powerIntervalFromScaled (397132003106164787/500000000000000000:ℚ) (7132134091442,7135705538026), powerIntervalFromScaled (413254411567953683/500000000000000000:ℚ) (7560980166161,7564112100442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859)⟩,⟨powerIntervalFromScaled (610775973553414787/500000000000000000:ℚ) (13407138585331,13412971336537), powerIntervalFromScaled (629428011550303683/500000000000000000:ℚ) (14011239482969,14018251527882)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23308858437925,23401214213795)⟩,⟨powerIntervalFromScaled (19135619299187813/40000000000000000:ℚ) (3389598036691,3395034352890), powerIntervalFromScaled (10112895759254847/20000000000000000:ℚ) (3676678014236,3682131312043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26529704428145,26650936189948)⟩,⟨powerIntervalFromScaled (31928739212259813/40000000000000000:ℚ) (7184297227050,7187817206987), powerIntervalFromScaled (16612339711560847/20000000000000000:ℚ) (7616187619096,7619260313505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282)⟩,⟨powerIntervalFromScaled (49058067519799813/40000000000000000:ℚ) (13486001713924,13491986159605), powerIntervalFromScaled (25278543428228847/20000000000000000:ℚ) (14094011831751,14101188514369)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23308858437925,23401214213795), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (240036783892675307/500000000000000000:ℚ) (3407110381479,3412548735505), powerIntervalFromScaled (253724023985354177/500000000000000000:ℚ) (3695933114319,3701386332838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26529704428145,26650936189948), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (401079083403675307/500000000000000000:ℚ) (7236385522388,7239853550259), powerIntervalFromScaled (417355203114654177/500000000000000000:ℚ) (7671324020526,7674336960304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770)⟩,⟨powerIntervalFromScaled (615668448853825307/500000000000000000:ℚ) (13564776983578,13570913639048), powerIntervalFromScaled (634491928637304177/500000000000000000:ℚ) (14176702070854,14184043949352)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23491478110626,23585417580620)⟩,⟨powerIntervalFromScaled (60216856611609869/125000000000000000:ℚ) (3424424055464,3429864293111), powerIntervalFromScaled (509229410795536307/1000000000000000000:ℚ) (3714985818082,3720438811887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (325628606513/205579776000:ℚ) (26757665920754,26881014103687)⟩,⟨powerIntervalFromScaled (100760380687659869/125000000000000000:ℚ) (7288397045516,7291812644288), powerIntervalFromScaled (838789063102236307/1000000000000000000:ℚ) (7726387373109,7729340052221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108)⟩,⟨powerIntervalFromScaled (154525944450547369/125000000000000000:ℚ) (13643462451078,13649751821622), powerIntervalFromScaled (1274026058244336307/1000000000000000000:ℚ) (14259308186616,14266815808778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23491478110626,23585417580620), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246)⟩,⟨powerIntervalFromScaled (483374315262271157/1000000000000000000:ℚ) (3441537671458,3446979643516), powerIntervalFromScaled (127747212978568837/250000000000000000:ℚ) (3733834653809,3739287282877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (26757665920754,26881014103687), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294)⟩,⟨powerIntervalFromScaled (809993096275071157/1000000000000000000:ℚ) (7340329877827,7343692578826), powerIntervalFromScaled (210713233579768837/250000000000000000:ℚ) (7781375692805,7784267613910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963)⟩,⟨powerIntervalFromScaled (1241063641146971157/1000000000000000000:ℚ) (13722056183648,13728498764555), powerIntervalFromScaled (319763437996493837/250000000000000000:ℚ) (14341828175850,14349502079097)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246), powerIntervalFromScaled (615050850653/411159552000:ℚ) (23674857199093,23770393682310)⟩,⟨powerIntervalFromScaled (96998386491782517/200000000000000000:ℚ) (3458449860575,3463893422777), powerIntervalFromScaled (512726346916901291/1000000000000000000:ℚ) (3752478167989,3757930297645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294), powerIntervalFromScaled (108975970129/68526592000:ℚ) (26986666718677,27112150194238)⟩,⟨powerIntervalFromScaled (162777659823222517/200000000000000000:ℚ) (7392182113919,7395491456802), powerIntervalFromScaled (846901998109701291/1000000000000000000:ℚ) (7836287008721,7839117683148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882)⟩,⟨powerIntervalFromScaled (249181026779842517/200000000000000000:ℚ) (13800556258891,13807152535477), powerIntervalFromScaled (1284066916274101291/1000000000000000000:ℚ) (14424260045745,14432100757162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (23674857199093,23770393682310), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432)⟩,⟨powerIntervalFromScaled (486587682151866057/1000000000000000000:ℚ) (3475159272120,3480604285077), powerIntervalFromScaled (514441871506065549/1000000000000000000:ℚ) (3770914925221,3776366426073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (26986666718677,27112150194238), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (817768634110266057/1000000000000000000:ℚ) (7443951861443,7447207394169), powerIntervalFromScaled (850936232811565549/1000000000000000000:ℚ) (7891119362994,7893888310713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296)⟩,⟨powerIntervalFromScaled (1250732013525066057/1000000000000000000:ℚ) (13878960764682,13885711212323), powerIntervalFromScaled (1289065528992465549/1000000000000000000:ℚ) (14506601813803,14514609850167)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925)⟩,⟨powerIntervalFromScaled (480497045746477441/1000000000000000000:ℚ) (3411521153207,3416959999444), powerIntervalFromScaled (32840741929557273/62500000000000000:ℚ) (3889921702670,3895365960387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098)⟩,⟨powerIntervalFromScaled (813969585075077441/1000000000000000000:ℚ) (7393265415545,7396573637913), powerIntervalFromScaled (54162817930638523/62500000000000000:ℚ) (8105237327267,8107759871924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749)⟩,⟨powerIntervalFromScaled (1247879763421377441/1000000000000000000:ℚ) (13832613735483,13839272968635), powerIntervalFromScaled (81666498115957273/62500000000000000:ℚ) (14797680438089,14806285511658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (120874276050932193/250000000000000000:ℚ) (3442820503686,3448262600668), powerIntervalFromScaled (26440577268740927/50000000000000000:ℚ) (3926470119414,3931911062507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (205393458526182193/250000000000000000:ℚ) (7494830792912,7498032922302), powerIntervalFromScaled (43732610644430927/50000000000000000:ℚ) (8215910114976,8218302004391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433)⟩,⟨powerIntervalFromScaled (314344592884657193/250000000000000000:ℚ) (13987150080294,13994114346722), powerIntervalFromScaled (65832089365560927/50000000000000000:ℚ) (14963527156941,14972476219227)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925)⟩,⟨powerIntervalFromScaled (243204616521106687/500000000000000000:ℚ) (3473289422647,3478734279183), powerIntervalFromScaled (266041487434392407/500000000000000000:ℚ) (3962162983968,3967600203664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783)⟩,⟨powerIntervalFromScaled (414559095308656687/500000000000000000:ℚ) (7596031276546,7599125668398), powerIntervalFromScaled (441319855777292407/500000000000000000:ℚ) (8326234400202,8328493850440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601)⟩,⟨powerIntervalFromScaled (633409049664506687/500000000000000000:ℚ) (14141267378588,14148538378777), powerIntervalFromScaled (663280539268192407/500000000000000000:ℚ) (15128981547301,15138276507444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277)⟩,⟨powerIntervalFromScaled (489233258892612799/1000000000000000000:ℚ) (3502918070119,3508365230349), powerIntervalFromScaled (267632984853278441/500000000000000000:ℚ) (3996989555902,4002422683501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (836602500367912799/1000000000000000000:ℚ) (7696852383787,7699837458093), powerIntervalFromScaled (445283707024478441/500000000000000000:ℚ) (8436195070396,8438320365830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666)⟩,⟨powerIntervalFromScaled (1276198789236512799/1000000000000000000:ℚ) (14294950866904,14302530223647), powerIntervalFromScaled (668210835572728441/500000000000000000:ℚ) (15294028175897,15303670861456)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644)⟩,⟨powerIntervalFromScaled (19678760397232097/40000000000000000:ℚ) (3531696887100,3537145929492), powerIntervalFromScaled (134590085481675489/250000000000000000:ℚ) (4030939371085,4036368076963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760)⟩,⟨powerIntervalFromScaled (33761064423252097/40000000000000000:ℚ) (7797279826470,7800154067314), powerIntervalFromScaled (224608788284575489/250000000000000000:ℚ) (8545777205948,8547766698806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208)⟩,⟨powerIntervalFromScaled (51420811407936097/40000000000000000:ℚ) (14448185937178,14456075196048), powerIntervalFromScaled (336555848595775489/250000000000000000:ℚ) (15458651765019,15468643922421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (61827039481410593/125000000000000000:ℚ) (3559616592833,3565067129179), powerIntervalFromScaled (541365905224677907/1000000000000000000:ℚ) (4064002238981,4069426231585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (106423796240673093/125000000000000000:ℚ) (7897299507246,7900061462337), powerIntervalFromScaled (906242763165477907/1000000000000000000:ℚ) (8654966076612,8656818186526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989)⟩,⟨powerIntervalFromScaled (161847804077248093/125000000000000000:ℚ) (14600958134446,14609158764255), powerIntervalFromScaled (1355966079095177907/1000000000000000000:ℚ) (15622837190278,15633180485273)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25074445548079,25182387681207)⟩,⟨powerIntervalFromScaled (248587503920162401/500000000000000000:ℚ) (3586668182247,3592119856647), powerIntervalFromScaled (272141237462011971/500000000000000000:ℚ) (4096168240116,4101587264952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183)⟩,⟨powerIntervalFromScaled (429346814242662401/500000000000000000:ℚ) (7996897516045,7999545796250), powerIntervalFromScaled (456995040010811971/500000000000000000:ℚ) (8763747138083,8765460351630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989), powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966)⟩,⟨powerIntervalFromScaled (651992539169462401/500000000000000000:ℚ) (14753253154629,14761766547906), powerIntervalFromScaled (682824778849961971/500000000000000000:ℚ) (15786569478412,15797265496522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25074445548079,25182387681207), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180)⟩,⟨powerIntervalFromScaled (49964491854997287/100000000000000000:ℚ) (3612842923567,3618295411408), powerIntervalFromScaled (27355493397399587/50000000000000000:ℚ) (4127427723690,4132841562305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (86593623773807287/100000000000000000:ℚ) (8096060126681,8098593405552), powerIntervalFromScaled (46083847055919587/50000000000000000:ℚ) (8872106028696,8873678898940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299)⟩,⟨powerIntervalFromScaled (131312807061887287/100000000000000000:ℚ) (14905056842374,14913884315827), powerIntervalFromScaled (68763683207994587/50000000000000000:ℚ) (15949833805165,15960884052144)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25454907794741,25566286822736)⟩,⟨powerIntervalFromScaled (125506470518276047/250000000000000000:ℚ) (3638132356091,3643585363023), powerIntervalFromScaled (274923951396126601/500000000000000000:ℚ) (4157771305346,4163179774305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427)⟩,⟨powerIntervalFromScaled (218279512632051047/250000000000000000:ℚ) (8194773793585,8197190806890), powerIntervalFromScaled (464651592680676601/500000000000000000:ℚ) (8980028566257,8981459712283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370)⟩,⟨powerIntervalFromScaled (330552814776451047/250000000000000000:ℚ) (15056355188987,15065497983976), powerIntervalFromScaled (692419116977826601/500000000000000000:ℚ) (16112615493245,16124021395535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25454907794741,25566286822736), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181)⟩,⟨powerIntervalFromScaled (31519858369918429/62500000000000000:ℚ) (3662528288110,3667981549011), powerIntervalFromScaled (552496399497182663/1000000000000000000:ℚ) (4187189865074,4192592814925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (55014932565218429/62500000000000000:ℚ) (8293025148666,8295324693908), powerIntervalFromScaled (936868653122882663/1000000000000000000:ℚ) (9087500744977,9088788851426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787)⟩,⟨powerIntervalFromScaled (83202155925818429/62500000000000000:ℚ) (15207134330401,15216593613412), powerIntervalFromScaled (1394343104057782663/1000000000000000000:ℚ) (16274900010309,16286662915498)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888)⟩,⟨powerIntervalFromScaled (244709733504732757/500000000000000000:ℚ) (3504874512696,3510321811943), powerIntervalFromScaled (574522221751207253/1000000000000000000:ℚ) (4434384912529,4439729598590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (435098930406632757/500000000000000000:ℚ) (8154589972064,8157054527645), powerIntervalFromScaled (968814783405207253/1000000000000000000:ℚ) (9545775240442,9546432571494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316)⟩,⟨powerIntervalFromScaled (661548393058532757/500000000000000000:ℚ) (15071131313296,15080305024779), powerIntervalFromScaled (1430171255894007253/1000000000000000000:ℚ) (16891240852128,16904381339935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (246611964463948461/500000000000000000:ℚ) (3544923111372,3550372902085), powerIntervalFromScaled (579525629502256797/1000000000000000000:ℚ) (4491164176783,4496492555535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (441900687093498461/500000000000000000:ℚ) (8342318418561,8344558379362), powerIntervalFromScaled (983853787878256797/1000000000000000000:ℚ) (9763984612416,9764330060762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797)⟩,⟨powerIntervalFromScaled (670254974541848461/500000000000000000:ℚ) (15362624299317,15372412285908), powerIntervalFromScaled (1449096548828356797/1000000000000000000:ℚ) (17219728874190,17233617304552)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248)⟩,⟨powerIntervalFromScaled (496668588976291253/1000000000000000000:ℚ) (3581308929095,3586760402112), powerIntervalFromScaled (7302102848065387/12500000000000000:ℚ) (4544054259344,4549366491227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (897158059229191253/1000000000000000000:ℚ) (8527959194199,8529970910738), powerIntervalFromScaled (12483092894371637/12500000000000000:ℚ) (9980160175461,9980189534314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551)⟩,⟨powerIntervalFromScaled (1357680191792791253/1000000000000000000:ℚ) (15651780632163,15662186094207), powerIntervalFromScaled (18347259018444137/12500000000000000:ℚ) (17545995219410,17560635757511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272)⟩,⟨powerIntervalFromScaled (15617256288445823/31250000000000000:ℚ) (3613981218706,3619433735534), powerIntervalFromScaled (294224320242075611/500000000000000000:ℚ) (4592992573227,4598289052456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (28445838010283323/31250000000000000:ℚ) (8711414313598,8713194598834), powerIntervalFromScaled (506597248423975611/500000000000000000:ℚ) (10193906516641,10194196944262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670)⟩,⟨powerIntervalFromScaled (42956449693020823/31250000000000000:ℚ) (15938496905298,15949522474438), powerIntervalFromScaled (743111265111975611/500000000000000000:ℚ) (17869929383615,17885325578599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27602113972448,27733381321222)⟩,⟨powerIntervalFromScaled (502473539607133199/1000000000000000000:ℚ) (3642893426646,3648346502123), powerIntervalFromScaled (59236551314219619/100000000000000000:ℚ) (4637920523236,4643201860677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (923126564616733199/1000000000000000000:ℚ) (8892588323675,8894134445100), powerIntervalFromScaled (102749378705039619/100000000000000000:ℚ) (10405379022267,10405992431239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366)⟩,⟨powerIntervalFromScaled (1391287439237333199/1000000000000000000:ℚ) (16222671816740,16234319563613), powerIntervalFromScaled (150442075265659619/100000000000000000:ℚ) (18191422968814,18207577761263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27602113972448,27733381321222), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (252415698622287231/500000000000000000:ℚ) (3668003166815,3673456451582), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (467868120679737231/500000000000000000:ℚ) (9071388231078,9072697902757), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (703861126217987231/500000000000000000:ℚ) (16504206119641,16516477561607), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T8Pack4Fast.wy smallRowParametersB4T8Pack4Fast.wz smallRowParametersB4T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6117992273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4389120273129/8000000000000:ℚ)):ℝ)*|v|^p+(((94609/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6750542273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3742222273129/8000000000000:ℚ)):ℝ)*|v|^p+(((12733/125000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
